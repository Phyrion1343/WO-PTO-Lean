import OneYTruth.Gap.Bounding

/-!
# Dynamic allocation on a strong reflection table (§3.3)

The environment first moves below the control point. The next price
may be chosen after seeing this copy. Each subsequent reflection uses the
original control and a larger frozen prefix. All supported incoming edges
are copied to every new point, including the reserve.
-/
namespace OmegaY.PTO.Gap.Allocation
open OmegaY.Keys

universe u
variable {K r n m : ℕ} {X : Type u} [LinearOrder X]
  {W : Bands K r X} {i j : ℕ} {q t : Key K X} {s : Finset X} {x b : X}

/-- Keys of frozen edges have all their non-marker coordinates in the prefix. -/
def Supported (t : Key K X) (s : Finset X) : Prop :=
  ∀ a (y : X), t a = ↑y → y ∈ s

omit [LinearOrder X] in
theorem Supported.mono {s' : Finset X} (h : Supported t s) (sub : s ⊆ s') :
    Supported t s' :=
  fun a y eq => sub (h a y eq)

theorem Supported.template (h : Supported t s) :
    ∃ v : Template K s.card, eval v (fun a => (s.orderIsoOfFin rfl a).val) = t := by
  let e := s.orderIsoOfFin rfl
  have each (a : Fin K) : ∃ z : Option (Fin s.card),
      (match z with
       | none => (⊤ : WithTop X)
       | some u => ↑(e u).val) = t a := by
    cases eq : t a with
    | top => exact ⟨none,rfl⟩
    | coe y =>
      refine ⟨some (e.symm ⟨y,h a y eq⟩),?_⟩
      simp
  choose v hv using each
  refine ⟨v,?_⟩
  funext a
  have p := hv a
  cases g : v a <;> simpa [eval,e,g] using p

omit [LinearOrder X] in
theorem eval_supported {g : Fin n → X} (frozen : ∀ a, g a ∈ s)
    (v : Template K n) : Supported (eval v g) s := by
  intro a y eq
  cases h : v a with
  | none => simp [eval,h] at eq
  | some z =>
    simp [eval,h] at eq
    exact eq ▸ frozen z

/-- A set of frozen points can be enlarged to include the physical
coordinates of a price selected after the first reflection. -/
theorem include_key (bd : ∀ a ∈ s, a < x)
    (early : ∀ a (y : X), t a = ↑y → y < x) :
    ∃ s' : Finset X, s ⊆ s' ∧ Supported t s' ∧ ∀ a ∈ s', a < x := by
  let vals (a : Fin K) : Finset X := WithTop.recTopCoe ∅ (fun y => {y}) (t a)
  have mem (a : Fin K) (y : X) : y ∈ vals a ↔ t a = ↑y := by
    unfold vals
    cases t a <;> simp [eq_comm]
  refine ⟨s ∪ Finset.univ.biUnion vals,Finset.subset_union_left,?_,?_⟩
  · intro a y e
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,(mem a y).mpr e⟩)
  · intro a ha
    rcases Finset.mem_union.mp ha with l | l
    · exact bd a l
    obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp l
    exact early p a ((mem p a).mp h)

/-- Copy one control point. The prefix is kept pointwise fixed, so
every supported incoming edge may use its original key unchanged. -/
theorem fresh (control : W.R i q x b) (cheaper : Earlier j t i q)
    (lower : W.R j t x b) (supported : Supported t s) (bd : ∀ a ∈ s, a < x) :
    ∃ e, (∀ a ∈ s, a < e) ∧ e < x ∧ W.R j t e x ∧
      ∀ l u a, a ∈ s → Supported u s → W.R l u a x → W.R l u a e := by
  let f := fun a => (s.orderIsoOfFin rfl a).val
  have low : ∀ a ∈ insert x s, a < b := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|mem
    · exact (W.valid control).2.2
    · exact (bd _ mem).trans (W.valid control).2.2
  have add : ∀ a ∈ s, a ∈ insert x s := fun _ l => Finset.mem_insert_of_mem l
  have self := Finset.mem_insert_self x s
  obtain ⟨p,mono,small,fix,inner,ends⟩ :=
    on_set W (insert x s) self low control f (fun a => add _ (s.orderIsoOfFin rfl a).2)
  have frozen (a) (ha : a ∈ s) : p a = a := fix a (add _ ha) (bd _ ha)
  have pre : p ∘ f = f := funext fun a => frozen _ (s.orderIsoOfFin rfl a).2
  refine ⟨p x,?_,small x self,?_,?_⟩
  · intro a ha
    exact (frozen a ha).symm.trans_lt (mono (add _ ha) self (bd a ha))
  · obtain ⟨v,hv⟩ := supported.template
    have new := ends j v x self
    rw [pre,show eval v f = t from hv] at new
    exact new cheaper lower
  · intro l u a ha su edge
    obtain ⟨v,hv⟩ := su.template
    have copy := inner l v a (add _ ha) x self
    rw [pre,show eval v f = u from hv,frozen _ ha] at copy
    exact copy edge

/-- Every slot supports the next receiver and every later sibling.
The old environment is available at each of the slots independently. -/
structure Slots (W : Bands K r X) (s : Finset X) (x : X)
    (j : ℕ) (t : Key K X) (v : Fin m → X) : Prop where
  mono : StrictMono v
  after : ∀ a ∈ s, ∀ z, a < v z
  toCut : ∀ z, W.R j t (v z) x
  between : ∀ a z, a < z → W.R j t (v a) (v z)
  capture : ∀ l u a, a ∈ s → Supported u s → W.R l u a x → ∀ z, W.R l u a (v z)

theorem slots (control : W.R i q x b) (cheaper : Earlier j t i q)
    (lower : W.R j t x b) (supported : Supported t s) (bd : ∀ a ∈ s, a < x)
    (m : ℕ) : ∃ v : Fin m → X, Slots W s x j t v := by
  induction m generalizing s with
  | zero =>
    exact ⟨Fin.elim0,fun a => Fin.elim0 a,fun _ _ z => Fin.elim0 z,
      fun z => Fin.elim0 z,fun a => Fin.elim0 a,fun _ _ _ _ _ _ z => Fin.elim0 z⟩
  | succ m ih =>
    obtain ⟨e,after,low,back,link⟩ := fresh control cheaper lower supported bd
    have sub := Finset.subset_insert e s
    have below : ∀ a ∈ insert e s, a < x := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|l
      · exact low
      · exact bd _ l
    obtain ⟨v,h⟩ := ih (supported.mono sub) below
    have ee := Finset.mem_insert_self e s
    let w := Fin.cons (α := fun _ => X) e v
    have rest (z : Fin m) : w z.succ = v z := Fin.cons_succ _ _ _
    have rel (a z : Fin (m+1)) (l : a < z) : W.R j t (w a) (w z) := by
      cases z using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ l).elim
      | succ z =>
        rw [rest]
        cases a using Fin.cases with
        | zero => exact h.capture j t e ee (supported.mono sub) back z
        | succ a =>
          rw [rest]
          exact h.between a z (Fin.succ_lt_succ_iff.mp l)
    refine ⟨w,fun a z l => (W.valid (rel a z l)).2.2,?_,?_,rel,?_⟩
    · intro a ha z
      cases z using Fin.cases with
      | zero => exact after _ ha
      | succ z => rw [rest]; exact h.after _ (sub ha) z
    · intro z
      cases z using Fin.cases with
      | zero => exact back
      | succ z => rw [rest]; exact h.toCut z
    · intro l u a ha su edge z
      cases z using Fin.cases with
      | zero => exact link l u a ha su edge
      | succ z => rw [rest]; exact h.capture _ _ _ (sub ha) (su.mono sub) edge z

variable {f g : Fin n → X} {c : Fin n}

/-- The point e is the new reserve. The block v contains exactly m points.
Take m=0 for a reserve alone, m=1 for a closure, or m=L+1 for an ordinal
name. All previously copied records precede the reserve. -/
structure Spawned (W : Bands K r X) (g : Fin n → X) (x : X)
    (j : ℕ) (t : Key K X) (e : X) (v : Fin m → X) : Prop where
  prior : ∀ a, g a < e
  keys : ∀ a (y : X), t a = ↑y → y < e
  reserve : W.R j t e x
  mono : StrictMono v
  bodies : ∀ z, W.R j t e (v z)
  siblings : ∀ a z, a < z → W.R j t (v a) (v z)
  result : ∀ z, W.R j t (v z) x
  available : ∀ l (u : Template K n) a, W.R l (eval u g) (g a) x →
    W.R l (eval u g) (g a) e ∧ ∀ z, W.R l (eval u g) (g a) (v z)
  expose : ∀ z l u, Earlier l u j t → Fits u (v z) → W.R l u (v z) x

theorem allocate_after (strong : Strong W) (control : W.R i q x b)
    (bd : ∀ a, g a < x) (cheaper : Earlier j t i q)
    (legal : Monotone (fun a => t a)) (early : ∀ a (y : X), t a = ↑y → y < x)
    (m : ℕ) : ∃ (e : X) (v : Fin m → X), Spawned W g x j t e v := by
  have small : ∀ a ∈ Finset.univ.image g, a < x := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    exact bd z
  obtain ⟨d,sub,key,h⟩ := include_key small early
  have frozen (a) := sub (Finset.mem_image_of_mem g (Finset.mem_univ a))
  have low := strong.1 control cheaper ⟨legal,fun a y hy => (early _ _ hy).le⟩
  obtain ⟨v,taken⟩ := slots control cheaper low key h (m+1)
  have later (z : Fin m) := taken.between 0 z.succ z.succ_pos
  refine ⟨v 0,fun z => v z.succ,fun a => taken.after _ (frozen a) 0,
    fun a y eq => taken.after _ (key a y eq) 0,taken.toCut 0,
    fun _ _ l => taken.mono (Fin.succ_lt_succ_iff.mpr l),later,
    fun _ _ l => taken.between _ _ (Fin.succ_lt_succ_iff.mpr l),
    fun z => taken.toCut z.succ,?_,?_⟩
  · intro l u a edge
    have all := taken.capture _ _ _ (frozen a) (eval_supported frozen u) edge
    exact ⟨all 0,fun z => all z.succ⟩
  · intro z l u lt fit
    exact strong.1 (taken.toCut z.succ) lt fit

/-- Full transition. The copied diagram is fixed *before* quantifying
over the lower price. The old control may pay for any finite block. -/
theorem allocate (strong : Strong W) (sf : StrictMono f) (bd : ∀ a, f a < b)
    (control : W.R i q (f c) b) :
    ∃ g, Reflected W f g c i q b ∧ f c < b ∧
      ∀ j (t : Key K X), Earlier j t i q → Monotone (fun a => t a) →
        (∀ a (y : X), t a = ↑y → y < f c) →
        ∀ m, ∃ (e : X) (v : Fin m → X), Spawned W g (f c) j t e v := by
  obtain ⟨g,copy⟩ := reflect sf bd control
  exact ⟨g,copy,bd c,fun _ _ => allocate_after strong control copy.below⟩

/-- A price chosen as a template in the copied diagram automatically
has its entire physical support below the control. -/
theorem allocate_template (strong : Strong W) (control : W.R i q (f c) b)
    (copy : Reflected W f g c i q b) (t' : Template K n)
    (cheaper : Earlier j (eval t' g) i q)
    (legal : Monotone (fun a => eval t' g a)) (m : ℕ) :
    ∃ (e : X) (v : Fin m → X), Spawned W g (f c) j (eval t' g) e v := by
  apply allocate_after strong control copy.below cheaper legal _ m
  intro a y eq
  cases p : t' a with
  | none => simp [eval,p] at eq
  | some z =>
    simp [eval,p] at eq
    exact eq ▸ copy.below z

/-- Any original low-price reference is transported to the reserve, all
new closure bodies, and the continuation at the original cut. -/
theorem captures {e : X} {v : Fin m → X} (copy : Reflected W f g c i q b)
    (spawn : Spawned W g (f c) j t e v) {l : ℕ} {u : Template K n} {a : Fin n}
    (low : Earlier l (eval u f) i q) (edge : W.R l (eval u f) (f a) b) :
    W.R l (eval u g) (g a) (f c) ∧ W.R l (eval u g) (g a) e ∧
    ∀ z, W.R l (eval u g) (g a) (v z) := by
  have ret := copy.returned l u a low edge
  exact ⟨ret,spawn.available _ _ _ ret⟩

end OmegaY.PTO.Gap.Allocation
#print axioms OmegaY.PTO.Gap.Allocation.slots
#print axioms OmegaY.PTO.Gap.Allocation.allocate
#print axioms OmegaY.PTO.Gap.Allocation.allocate_template
#print axioms OmegaY.PTO.Gap.Allocation.captures
