import OneYTruth.Gap.Bounding

/-!
# Unpacking a comprehension ticket (§4.3)

Two uses of the original register edge place the continuation and the
payload in separate copies. The second reflection freezes every point
of the first copy. The guard key itself may move on the second copy.
-/
namespace OmegaY.PTO.Gap.Unpack
open OmegaY.Keys

universe u
variable {K L r n : ℕ} {X : Type u} [LinearOrder X] {W : Bands K r X}
  {i j k : ℕ} {c d l v : Fin n} {f g h : Fin n → X} {b : X}
  {q t p : Template K n}

structure Twins (W : Bands K r X) (f g h : Fin n → X)
    (c : Fin n) (i : ℕ) (q : Template K n) (b : X) : Prop where
  first : Reflected W f g c i (eval q f) b
  second : Reflected W f h c i (eval q f) b
  sep : ∀ a, g a < h c
  bridge : ∀ j (t : Template K n) a, W.R j (eval t g) (g a) (f c) →
    W.R j (eval t g) (g a) (h c)

/-- Reflect a second time at the old register. Enumerate the union of
the supports, including all coordinates of both families of keys. -/
theorem twins (sf : StrictMono f) (bd : ∀ z, f z < b) (ctrl : W.R i (eval q f) (f c) b) :
    ∃ g h, Twins W f g h c i q b := by
  classical
  obtain ⟨g,A⟩ := reflect sf bd ctrl
  let s := Finset.univ.image f ∪ Finset.univ.image g
  have fs (a) : f a ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have gs (a) : g a ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have small : ∀ u ∈ s, u < b := by
    intro u hu
    rcases Finset.mem_union.mp hu with a|a
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp a
      exact bd z
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp a
      exact (A.below z).trans (bd c)
  let pair := Fin.append f g
  have inside (x) : pair x ∈ s := by
    cases x using Fin.addCases with
    | left a => simpa only [pair, Fin.append_left] using fs a
    | right a => simpa only [pair, Fin.append_right] using gs a
  obtain ⟨m,mn,low,fix,inn,ends⟩ := on_set W s (fs c) small ctrl pair inside
  have fg (a) := fix _ (gs a) (A.below a)
  have old (u : Template K n) : eval (relabel u (Fin.castAdd n)) pair = eval u f :=
    eval_relabel_of_labels _ _ _ _ (Fin.append_left f g)
  have new (u : Template K n) :
      eval (relabel u (Fin.castAdd n)) (m ∘ pair) = eval u (m ∘ f) :=
    eval_relabel_of_labels _ _ _ _ (fun a => congrArg m (Fin.append_left f g a))
  refine ⟨g,m ∘ f,A,⟨fun _ _ e => mn (fs _) (fs _) (sf e),
    fun a => low _ (fs a),fun a e => fix _ (fs a) (sf e),?_,?_⟩,?_,?_⟩
  · intro j u a z e
    have edge := inn j (relabel u (Fin.castAdd n)) _ (fs a) _ (fs z)
    rw [old,new] at edge
    exact edge e
  · intro j u a price e
    have edge := ends j (relabel u (Fin.castAdd n)) _ (fs a)
    rw [old,new] at edge
    exact edge price e
  · intro a
    exact (fg a).symm.trans_lt (mn (gs a) (fs c) (A.below a))
  · intro j u a e
    have edge := inn j (relabel u (Fin.natAdd n)) _ (gs a) _ (fs c)
    have before : eval (relabel u (Fin.natAdd n)) pair = eval u g :=
      eval_relabel_of_labels _ _ _ _ (Fin.append_right f g)
    have after : eval (relabel u (Fin.natAdd n)) (m ∘ pair) = eval u g :=
      eval_relabel_of_labels _ _ _ _ (fun a => (congrArg m (Fin.append_right f g a)).trans (fg a))
    rw [before,after,fg] at edge
    exact edge e

theorem shift_price (sf : StrictMono f) (sh : StrictMono h)
    (l : Earlier j (eval t f) i (eval q f)) : Earlier j (eval t h) i (eval q h) := by
  rcases l with ji|⟨e,lt⟩
  · exact .inl ji
  · have same (u : Template K n) : mapKey f (templateKey u) = eval u f :=
      map_eval f u id
    rw [← same t, ← same q] at lt
    exact .inr ⟨e,eval_lt_of_template_lt t q h sh ((mapKey_strict sf).lt_iff_lt.mp lt)⟩

theorem Twins.fix (a : Twins W f g h c i q b) (z : Fin n) (l : z < c) : g z = h z :=
  (a.first.fix z l).trans (a.second.fix z l).symm

theorem Twins.le (a : Twins W f g h c i q b) (z : Fin n) : g z ≤ h z := by
  rcases lt_or_ge z c with l|l
  · exact (a.fix z l).le
  · exact (a.sep z).le.trans (a.second.mono.monotone l)

/-- The two copies can share a single type table. -/
theorem Twins.table (a : Twins W f g h c i q b) (T : Fields K L n)
    (prior : ∀ z, (T z).Prior z) :
    ∃ E : X → Option (NameTy K X (OBlock L X)),
      (∀ z, E (g z) = some ((T z).atNames g)) ∧
      (∀ z, E (h z) = some ((T z).atNames h)) ∧
      (∀ x, E x = none ↔ (∀ z, x ≠ h z) ∧ (∀ z, x ≠ g z)) := by
  obtain ⟨E,eh,eg,d⟩ := NameTy.glue T prior a.second.mono a.first.mono a.fix a.sep
  exact ⟨E,eg,eh,d⟩

/-- Hand the first continuation to the second ticket without upgrading
the ordinary low-priced membership edge. -/
theorem Twins.forward (a : Twins W f g h c i q b) (strong : Strong W)
    (sf : StrictMono f) (ticket : W.R i (eval q f) (f c) (f d))
    (continuation : W.R j (eval t f) (f l) b)
    (low : Earlier j (eval t f) i (eval q f)) :
    W.R j (eval t g) (g l) (h d) := by
  have front := a.bridge j t l (a.first.returned j t l low continuation)
  have back := a.second.inner i q c d ticket
  have price := earlier_move a.le t (shift_price sf a.second.mono low)
  have ok := W.valid front
  exact strong.2 front (strong.1 back price (fit_later ok.2.1 ok.2.2.le))


/-- A public formula independent of the new real is unchanged on both copies. -/
theorem Twins.same_formula (a : Twins W f g h c i q b)
    {P : NameTy K (Fin n) (OBlock L (Fin n))} (pr : P.Prior c) :
    P.atNames h = P.atNames g := by
  apply P.rename_congr_on pr
  · exact fun j l => (a.fix j l).symm
  · exact fun _ e => funext (fun j => (a.fix _ (e j)).symm)

omit [LinearOrder X] in
theorem fixed_key {u : Template K n} {z : Fin n}
    (earlier : ∀ i j, u i = some j → j < z)
    (same : ∀ j, j < z → f j = g j) : eval u f = eval u g := by
  funext i
  simp only [eval,Pi.toLex_apply]
  cases e : u i with
  | none => rfl
  | some j => simp [same j (earlier i j e)]

/-- Full opening step up to the new receiver h d. The second register
is still linked to that receiver, and the payload has the type required
by the first continuation in the shared table. -/
theorem unpack (strong : Strong W) (sf : StrictMono f) (bd : ∀ z, f z < b)
    (ctrl : W.R i (eval q f) (f c) b) (ticket : W.R i (eval q f) (f c) (f d))
    (continuation : W.R j (eval t f) (f l) b) (low : Earlier j (eval t f) i (eval q f))
    (payload : W.R k (eval p f) (f v) (f d))
    (T : Fields K L n) (prior : ∀ z, (T z).Prior z)
    (typed : T l = .kont (T v)) (pr : (T v).Prior c) :
    ∃ (g h : Fin n → X) (E : X → Option (NameTy K X (OBlock L X))),
      Twins W f g h c i q b ∧
      (∀ z, E (g z) = some ((T z).atNames g)) ∧
      (∀ z, E (h z) = some ((T z).atNames h)) ∧
      E (g l) = some (.kont ((T v).atNames h)) ∧
      W.R j (eval t g) (g l) (h d) ∧ W.R k (eval p h) (h v) (h d) ∧
      W.R i (eval q h) (h c) (h d) ∧ h d < f c ∧ f c < b := by
  obtain ⟨g,h,a⟩ := twins sf bd ctrl
  obtain ⟨E,eg,eh,_⟩ := a.table T prior
  refine ⟨g,h,E,a,eg,eh,?_,a.forward strong sf ticket continuation low,
    a.second.inner _ _ _ _ payload,a.second.inner _ _ _ _ ticket,a.second.below _,bd c⟩
  rw [eg,typed,a.same_formula pr]
  rfl

/-- The domain of the following ordinary call. All of the first copy
and only the strict prefix of the second are relevant at the receiver. -/
def Live (g h : Fin n → X) (d : Fin n) : Set X :=
  {x | (∃ z, g z = x) ∨ (∃ z, z < d ∧ h z = x)}

theorem support_lt (sh : StrictMono h) (edge : W.R k (eval p h) (h v) (h d))
    (i : Fin K) (z : Fin n) (hit : p i = some z) : z < d := by
  have val := W.valid edge
  have he : eval p h i = ↑(h z) := by simp [eval,hit]
  exact sh.lt_iff_lt.mp ((val.2.1.2 i _ he).trans_lt val.2.2)

/-- The receiving continuation now performs an ordinary cut. Moving
the payload is mandatory even if its price is far below the register. -/
theorem call (sh : StrictMono h) (gd : ∀ a, g a < h d)
    (active : W.R j (eval t g) (g l) (h d))
    (payload : W.R k (eval p h) (h v) (h d))
    (order : Earlier k (eval p h) j (eval t g)) :
    ∃ m : X → X, StrictMonoOn m (Live g h d) ∧
      (∀ x ∈ Live g h d, m x < g l) ∧
      (∀ x ∈ Live g h d, x < g l → m x = x) ∧
      W.R k (eval p (m ∘ h)) (m (h v)) (g l) ∧
      (∀ j (u : Template K n) a z, z < d → W.R j (eval u h) (h a) (h z) →
        W.R j (eval u (m ∘ h)) (m (h a)) (m (h z))) ∧
      (∀ j (u : Template K n) a z, W.R j (eval u g) (g a) (g z) →
        W.R j (eval u (m ∘ g)) (m (g a)) (m (g z))) := by
  classical
  have vd := sh.lt_iff_lt.mp (W.valid payload).2.2
  let s := Finset.univ.image g ∪ (Finset.univ.filter (· < d)).image h
  have gs (z) : g z ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hs (z) (l : z < d) : h z ∈ s := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
  have inside {x} (u : x ∈ Live g h d) : x ∈ s := by
    rcases u with ⟨z,rfl⟩|⟨z,l,rfl⟩
    · exact gs z
    · exact hs z l
  have bound : ∀ x ∈ s, x < h d := by
    intro x p
    rcases Finset.mem_union.mp p with a|a
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp a
      exact gd z
    · obtain ⟨z,l,rfl⟩ := Finset.mem_image.mp a
      exact sh (Finset.mem_filter.mp l).2
  let clip (z : Fin n) := if z < d then h z else h v
  have keep (z) (l : z < d) : clip z = h z := if_pos l
  have support : ∀ z, clip z ∈ s := by
    intro z
    unfold clip
    split
    · exact hs z ‹_›
    · exact hs v vd
  let pair := Fin.append g clip
  have pairIn (x) : pair x ∈ s := by
    cases x using Fin.addCases with
    | left a => simpa only [pair, Fin.append_left] using gs a
    | right a => simpa only [pair, Fin.append_right] using support a
  obtain ⟨m,mn,mb,mf,inn,endp⟩ := on_set W s (gs l) bound active pair pairIn
  have second (u : Template K n) (cut : ∀ i j, u i = some j → j < d) :
      eval (relabel u (Fin.natAdd n)) pair = eval u h ∧
      eval (relabel u (Fin.natAdd n)) (m ∘ pair) = eval u (m ∘ h) := by
    constructor
    · exact (eval_relabel_of_labels u _ clip pair (Fin.append_right g clip)).trans
        (fixed_key cut keep)
    · exact (eval_relabel_of_labels u _ (m ∘ clip) (m ∘ pair)
        (fun a => congrArg m (Fin.append_right g clip a))).trans
        (fixed_key cut (fun z l => congrArg m (keep z l)))
  refine ⟨m,fun _ a _ b => mn (inside a) (inside b),
    fun x a => mb x (inside a),fun x a => mf x (inside a),?_,?_,?_⟩
  · have edge := endp k (relabel p (Fin.natAdd n)) _ (hs v vd)
    obtain ⟨old,new⟩ := second p (support_lt sh payload)
    rw [old,new] at edge
    exact edge order payload
  · intro j u a z zd e
    have az := sh.lt_iff_lt.mp (W.valid e).2.2
    have edge := inn j (relabel u (Fin.natAdd n)) _ (hs a (az.trans zd)) _ (hs z zd)
    obtain ⟨old,new⟩ := second u (fun i v p => (support_lt sh e i v p).trans zd)
    rw [old,new] at edge
    exact edge e
  · intro j u a z e
    have edge := inn j (relabel u (Fin.castAdd n)) _ (gs a) _ (gs z)
    have old : eval (relabel u (Fin.castAdd n)) pair = eval u g :=
      eval_relabel_of_labels _ _ _ _ (Fin.append_left g clip)
    have new : eval (relabel u (Fin.castAdd n)) (m ∘ pair) = eval u (m ∘ g) :=
      eval_relabel_of_labels _ _ _ _ (fun a => congrArg m (Fin.append_left g clip a))
    rw [old,new] at edge
    exact edge e

/-- A ticket can be unpacked and its payload supplied to the continuation.
The payload price refers only to names already present when registering.
The continuation price is free to mention points after the registration. -/
theorem unpack_call (strong : Strong W) (sf : StrictMono f) (bd : ∀ z, f z < b)
    (ctrl : W.R i (eval q f) (f c) b) (ticket : W.R i (eval q f) (f c) (f d))
    (continuation : W.R j (eval t f) (f l) b) (low : Earlier j (eval t f) i (eval q f))
    (payload : W.R k (eval p f) (f v) (f d)) (cheaper : Earlier k (eval p f) j (eval t f))
    (frozen : ∀ i z, p i = some z → z < c)
    (T : Fields K L n) (prior : ∀ z, (T z).Prior z)
    (typed : T l = .kont (T v)) (pr : (T v).Prior c) :
    ∃ (g h : Fin n → X) (m : X → X) (E : X → Option (NameTy K X (OBlock L X))),
      Twins W f g h c i q b ∧
      (∀ z, E (g z) = some ((T z).atNames g)) ∧
      (∀ z, E (h z) = some ((T z).atNames h)) ∧
      StrictMonoOn m (Live g h d) ∧
      (∀ x ∈ Live g h d, m x < g l) ∧
      (∀ x ∈ Live g h d, x < g l → m x = x) ∧
      E (g l) = some (.kont ((T v).atNames (m ∘ h))) ∧
      W.R k (eval p (m ∘ h)) (m (h v)) (g l) ∧
      (∀ j (u : Template K n) a z, z < d → W.R j (eval u h) (h a) (h z) →
        W.R j (eval u (m ∘ h)) (m (h a)) (m (h z))) ∧
      (∀ j (u : Template K n) a z, W.R j (eval u g) (g a) (g z) →
        W.R j (eval u (m ∘ g)) (m (g a)) (m (g z))) ∧
      g l < h d ∧ h d < f c ∧ f c < b := by
  obtain ⟨g,h,E,a,eg,eh,ty,active,stored,back,desc⟩ :=
    unpack strong sf bd ctrl ticket continuation low payload T prior typed pr
  have order := shift_price sf a.first.mono cheaper
  rw [fixed_key frozen a.fix] at order
  have gd (x) := (a.sep x).trans (W.valid back).2.2
  obtain ⟨m,mn,mb,mf,edge,inn,inn'⟩ := call a.second.mono gd active stored order
  refine ⟨g,h,m,E,a,eg,eh,mn,mb,mf,?_,edge,inn,inn',gd l,desc⟩
  have old : (T v).Prior l := by
    have x := prior l
    rw [typed] at x
    exact x
  have eq : (T v).atNames (m ∘ h) = (T v).atNames (m ∘ g) := by
    apply (T v).rename_congr_on pr
    · exact fun z zl => congrArg m (a.fix z zl).symm
    · exact fun _ u => funext (fun z => congrArg m (a.fix _ (u z)).symm)
  have keep (z) (zl : z < l) : m (g z) = g z :=
    mf _ (.inl ⟨z,rfl⟩) (a.first.mono zl)
  have eq' : (T v).atNames (m ∘ g) = (T v).atNames g := by
    apply (T v).rename_congr_on old
    · exact keep
    · exact fun _ u => funext (fun z => keep _ (u z))
  rw [eg,typed,eq,eq']
  rfl

end OmegaY.PTO.Gap.Unpack
#print axioms OmegaY.PTO.Gap.Unpack.twins
#print axioms OmegaY.PTO.Gap.Unpack.Twins.forward
#print axioms OmegaY.PTO.Gap.Unpack.unpack
#print axioms OmegaY.PTO.Gap.Unpack.call
#print axioms OmegaY.PTO.Gap.Unpack.unpack_call
