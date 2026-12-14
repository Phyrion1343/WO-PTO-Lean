import OneYTruth.Gap.Heap
import OneYTruth.Gap.Allocation

/-!
# Continuing from the original reserve after a bounding cut

A joint reflection uses all the live locations. Even a key referring to
both copies may be used in the next instruction. The *reserve* pays for
that reflection and subsequent allocation. The guard pays only for
returning the bounded witness.
-/
namespace OmegaY.PTO.Gap.Heap
open OmegaY.Keys Allocation
universe u
variable {K L n r i j k : ℕ} {X : Type u} [LinearOrder X] {W : Bands K r X}
  {H : Store K L n} {f g h : Fin n → X} {b e : X} {c d : Fin n}
  {q : Key K X}

/-- The enumeration of a union can have repetitions and need not be sorted. -/
structure Joint (W : Bands K r X) (p : Fin n → X) (m : X → X)
    (i : ℕ) (q : Key K X) (e b : X) : Prop where
  mono : ∀ a z, p a < p z → m (p a) < m (p z)
  below : ∀ a, m (p a) < e
  fix : ∀ a, p a < e → m (p a) = p a
  inner : ∀ l (t : Template K n) a z, W.R l (eval t p) (p a) (p z) →
    W.R l (eval t (m ∘ p)) (m (p a)) (m (p z))
  outer : ∀ l (t : Template K n) a, Earlier l (eval t p) i q →
    W.R l (eval t p) (p a) b → W.R l (eval t (m ∘ p)) (m (p a)) e

theorem joint {p : Fin n → X} (bd : ∀ a, p a < b) (inP : ∃ a, p a = e)
    (control : W.R i q e b) : ∃ m, Joint W p m i q e b := by
  classical
  let s := Finset.univ.image p
  have mem (a) : p a ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have se : e ∈ s := by obtain ⟨a,rfl⟩ := inP; exact mem a
  have small : ∀ x ∈ s, x < b := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact bd a
  obtain ⟨m,sm,below,fix,inn,out⟩ := on_set W s se small control p mem
  exact ⟨m,fun a z => sm (mem a) (mem z),fun a => below _ (mem a),
    fun a => fix _ (mem a),fun l t a z => inn l t _ (mem a) _ (mem z),
    fun l t a => out l t _ (mem a)⟩

variable {N : ℕ} {p : Fin N → X} {m : X → X}

theorem Joint.part (a : Joint W p m i q e b) (ix : Fin n → Fin N)
    (ids : ∀ z, p (ix z) = f z) : Joint W f m i q e b := by
  have old (t : Template K n) : eval (relabel t ix) p = eval t f :=
    eval_relabel_of_labels _ _ _ _ ids
  have new (t : Template K n) : eval (relabel t ix) (m ∘ p) = eval t (m ∘ f) :=
    eval_relabel_of_labels _ _ _ _ (fun z => congrArg m (ids z))
  constructor
  · intro u v
    simpa only [ids] using a.mono (ix u) (ix v)
  · intro u
    simpa only [ids] using a.below (ix u)
  · intro u
    simpa only [ids] using a.fix (ix u)
  · intro l t u v
    simpa only [ids,old,new] using a.inner l (relabel t ix) (ix u) (ix v)
  · intro l t u
    simpa only [ids,old,new] using a.outer l (relabel t ix) (ix u)

theorem Joint.valid (a : Joint W f m i q e b) (s : Valid W H f) :
    Valid W H (m ∘ f) :=
  ⟨fun _ _ l => a.mono _ _ (s.mono l),s.prior,s.names,s.blocks,
    fun z l w => a.inner _ _ _ _ (s.links z l w)⟩

theorem Overlay.move (o : Overlay W H g h c)
    (a : Joint W (Fin.append g h) m i q e b) :
    Overlay W H (m ∘ g) (m ∘ h) c := by
  have A := a.part _ (Fin.append_left g h)
  have B := a.part _ (Fin.append_right g h)
  refine ⟨A.valid o.first,B.valid o.second,fun z w => congrArg m (o.fix z w),?_⟩
  intro z
  have lt := a.mono (Fin.natAdd n z) (Fin.castAdd n c)
  rw [Fin.append_right,Fin.append_left] at lt
  exact lt (o.below z)

/-- Given an actual next price, all references in either copy can reach
the new reserve, new closure bodies, and the next endpoint. -/
theorem Joint.capture (a : Joint W p m i q e b)
    (ix : Fin n → Fin N) (ids : ∀ z, p (ix z) = f z)
    {t : Key K X} {u : X} {v : Fin k → X} (alloc : Spawned W (m ∘ p) e j t u v)
    {l : ℕ} {w : Template K n} {z : Fin n}
    (cheap : Earlier l (eval w f) i q) (edge : W.R l (eval w f) (f z) b) :
    W.R l (eval w (m ∘ f)) (m (f z)) e ∧ W.R l (eval w (m ∘ f)) (m (f z)) u ∧
    ∀ y, W.R l (eval w (m ∘ f)) (m (f z)) (v y) := by
  have keep := (a.part ix ids).outer _ _ _ cheap edge
  have next := alloc.available l (relabel w ix) (ix z)
  have new : eval (relabel w ix) (m ∘ p) = eval w (m ∘ f) :=
    eval_relabel_of_labels _ _ _ _ (fun y => congrArg m (ids y))
  rw [new,Function.comp_apply,ids] at next
  exact ⟨keep,next keep⟩

theorem Overlay.resume (o : Overlay W H g h c) (bd : ∀ z, g z < b)
    (control : W.R i q (g d) b) :
    ∃ m, Joint W (Fin.append g h) m i q (g d) b ∧
      Overlay W H (m ∘ g) (m ∘ h) c := by
  have small : ∀ z, Fin.append g h z < b := by
    intro z
    cases z using Fin.addCases with
    | left z => rw [Fin.append_left]; exact bd z
    | right z => rw [Fin.append_right]; exact (o.below z).trans (bd c)
  obtain ⟨m,a⟩ := joint small ⟨_,Fin.append_left g h d⟩ control
  exact ⟨m,a,o.move a⟩

/-- A reference captured at the old receiver d still uses exactly its
old key in the first copy. -/
theorem retained {t : Template K n} {z : Fin n}
    (sf : StrictMono f) (fix : ∀ y, y < d → g y = f y)
    (edge : W.R i (eval t f) (f z) (f d)) :
    W.R i (eval t g) (g z) (f d) ∧ eval t g = eval t f ∧ g z = f z := by
  have sz := fix _ (sf.lt_iff_lt.mp (W.valid edge).2.2)
  have eq := Unpack.fixed_key (Unpack.support_lt sf edge) fix
  rw [sz,eq]
  exact ⟨edge,rfl,rfl⟩

/-- End-to-end local transition from the ordinary call to the next
allocation. z is the *captured* reserve, and u is its captured price.
The next price can be chosen on the combined relocated heap. -/
theorem bound_and_resume (s : Valid W H f) (strong : Strong W) (bd : ∀ y, f y < b)
    {cost power : ℕ} {pay : Key K X} {z : Fin n} {u : Template K n}
    (invoke : W.R cost pay (f d) b) (guard : W.R i q (f c) (f d))
    (held : (⟨z,power,u⟩ : Link K (Fin n)) ∈ (H d).env)
    (enough : Earlier i q power (eval u f))
    (P : PublicTy K L n) (frozen : P.Frozen c) (a : OBlock L (Fin n))
    (ad : ∀ y, a y < d) (x : Fin n) (typed : (H x).ty = P.openWitness a)
    (v : Template K n) (first : Earlier j (eval v f) cost pay)
    (low : Earlier j (eval v f) i q) (edge : W.R j (eval v f) (f x) b) :
    ∃ g h m, (H d).place g = (H d).place f ∧ (∀ y, y < d → g y = f y) ∧
      Joint W (Fin.append g h) m power (eval u f) (f z) (f d) ∧
      Overlay W H (m ∘ g) (m ∘ h) c ∧
      (∀ y, m (h (a y)) < m (f c)) ∧
      ((H x).place (m ∘ h)).ty = P.interpret (m ∘ g) ((m ∘ h) ∘ a) ∧
      f z < f d ∧ f d < b ∧
      ∀ l (t : Template K (n+n)),
        let next := eval t (m ∘ Fin.append g h)
        Earlier l next power (eval u f) → Monotone (fun o => next o) →
        ∀ count, ∃ (new : X) (w : Fin count → X),
          Spawned W (m ∘ Fin.append g h) (f z) l next new w ∧
          W.R j (eval v (m ∘ h)) (m (h x)) (f z) ∧
          W.R j (eval v (m ∘ h)) (m (h x)) new ∧
          (∀ y, W.R j (eval v (m ∘ h)) (m (h x)) (w y)) ∧
          (∀ l' (t' : Template K n) y, Earlier l' (eval t' f) power (eval u f) →
            W.R l' (eval t' f) (f y) (f d) →
            W.R l' (eval t' (m ∘ g)) (m (g y)) (f z) ∧
            W.R l' (eval t' (m ∘ g)) (m (g y)) new ∧
            ∀ a', W.R l' (eval t' (m ∘ g)) (m (g y)) (w a')) := by
  obtain ⟨g,h,o,small,fix,body,_,_,_,price,back,dec⟩ :=
    callback s strong bd invoke guard P frozen a ad x typed v first low edge
  have control : W.R power (eval u f) (f z) (f d) := s.links d _ held
  have zd := (W.valid control).2.2
  have gz := fix _ (s.mono.lt_iff_lt.mp zd)
  have here : W.R power (eval u f) (g z) (f d) := by rw [gz]; exact control
  obtain ⟨m,J,A⟩ := o.resume small here
  rw [gz] at J
  have gc := fix _ (s.mono.lt_iff_lt.mp (W.valid guard).2.2)
  have cost' : Earlier j (eval v h) power (eval u f) := by
    rcases price with ji | ⟨rfl,p⟩ <;> rcases enough with it | ⟨rfl,t⟩
    · exact Or.inl (ji.trans it)
    · exact Or.inl ji
    · exact Or.inl it
    · exact Or.inr ⟨rfl,p.trans t⟩
  refine ⟨g,h,m,body,fix,J,A,?_,?_,zd,dec,?_⟩
  · exact fun y => (A.below (a y)).trans_eq (congrArg m gc)
  · change (H x).ty.atNames (m ∘ h) = _
    rw [typed]
    exact P.public_rebind a _ _ c A.fix frozen
  · intro l t next cheaper legal count
    have early : ∀ o (y : X), next o = ↑y → y < f z := by
      intro o y eq
      cases p : t o with
      | none => simp [next,eval,p] at eq
      | some a' =>
        simp [next,eval,p] at eq
        exact eq ▸ J.below a'
    obtain ⟨new,w,spawn⟩ := allocate_after strong control J.below cheaper legal early count
    obtain ⟨end',new',all'⟩ := J.capture _ (Fin.append_right g h) spawn cost' back
    refine ⟨new,w,spawn,end',new',all',?_⟩
    intro l' t' y cheap ref
    obtain ⟨r,eq,_⟩ := retained s.mono fix ref
    rw [← eq] at cheap
    exact J.capture _ (Fin.append_left g h) spawn cheap r

end OmegaY.PTO.Gap.Heap
#print axioms OmegaY.PTO.Gap.Heap.Overlay.resume
#print axioms OmegaY.PTO.Gap.Heap.bound_and_resume
