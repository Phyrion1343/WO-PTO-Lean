import OneYTruth.OmegaPTO.FairFacts

/-!
# Interpreting finite positions and bounded keys in a band model

The map is total on naturals for convenience. Only its values on the
current finite positions are constrained.
-/
namespace OmegaY.PTO.Fair
open Keys

universe u v
variable {X : Type u} {Y : Type v} [LinearOrder X] [LinearOrder Y]
  {K r n i x y z c b : Nat} {q t : Key K Nat}
  {f : Nat → X} {g : Nat → Y} {A : Facts K}

def Inc (n : Nat) (f : Nat → X) := ∀ ⦃i j⦄, i < j → j < n → f i < f j

omit [LinearOrder X] in
theorem map_finite (h : Fits q x) {g : Nat → X} (e : ∀ y, y ≤ x → f y = g y) :
    mapKey f q = mapKey g q := by
  funext i
  cases v : q i with
  | top => simp [mapKey,v]
  | coe y => simp [mapKey,v,e _ (h.2 i y v)]

omit [LinearOrder X] in
theorem explicit_key (h : Fits q x) (l : x < n) :
    ∃ t : Template K n, ∀ f : Nat → X, eval t (fun i => f i.val) = mapKey f q := by
  have exists_index (i : Fin K) : ∃ a : Option (Fin n),
      ∀ f : Nat → X, (match a with
        | none => (⊤ : WithTop X)
        | some j => ↑(f j.val)) = WithTop.map f (q i) := by
    cases v : q i with
    | top => exact ⟨none,fun _ => rfl⟩
    | coe y => exact ⟨some ⟨y,(h.2 i y v).trans_lt l⟩,fun _ => rfl⟩
  choose t ht using exists_index
  exact ⟨t,fun f => funext fun i => ht i f⟩

theorem Inc.mono (a : Inc n f) (le : x ≤ y) (l : y < n) : f x ≤ f y := by
  rcases lt_or_eq_of_le le with t|rfl
  · exact (a t l).le
  · exact le_rfl

theorem Inc.fits (a : Inc n f) (h : Fits q x) (l : x < n) :
    Fits (mapKey f q) (f x) := by
  constructor
  · intro i j ij
    have e : q i ≤ q j := h.1 ij
    change WithTop.map f (q i) ≤ WithTop.map f (q j)
    cases v : q j with
    | top => exact le_top
    | coe y =>
      rw [v] at e
      cases w : q i with
      | top => simp [w] at e
      | coe z =>
        rw [w,WithTop.coe_le_coe] at e
        exact WithTop.coe_le_coe.mpr (a.mono e ((h.2 _ _ v).trans_lt l))
  · intro i y e
    cases v : q i with
    | top => simp [mapKey,v] at e
    | coe z =>
      simp [mapKey,v] at e
      exact e ▸ a.mono (h.2 i z v) l

theorem Inc.lt (a : Inc n f) (h : Fits q x) (l : x < n) (lt : t < q) :
    mapKey f t < mapKey f q := by
  obtain ⟨i,p,e⟩ := lt
  refine ⟨i,fun j v => ?_,?_⟩
  · simp [mapKey,p j v]
  change t i < q i at e
  change WithTop.map f (t i) < WithTop.map f (q i)
  cases w : t i with
  | top => simp [w] at e
  | coe z =>
    cases v : q i with
    | top => exact WithTop.coe_lt_top _
    | coe y =>
      rw [w,v,WithTop.coe_lt_coe] at e
      exact WithTop.coe_lt_coe.mpr (a e ((h.2 _ _ v).trans_lt l))

theorem Inc.le (a : Inc n f) (h : Fits q x) (l : x < n) (le : t ≤ q) :
    mapKey f t ≤ mapKey f q := by
  rcases lt_or_eq_of_le le with e|rfl
  · exact (a.lt h l e).le
  · exact le_rfl

/-- Literal prefix followed by the shifted old suffix. -/
def extend (f : Nat → X) (g : Fin b → X) (c : Nat) (x : Nat) :=
  if l : x < b then g ⟨x,l⟩ else f (x-(b-c))

omit [LinearOrder X] in
theorem extend_new {g : Fin b → X} (l : x < b) :
    extend f g c x = g ⟨x,l⟩ := dif_pos l

omit [LinearOrder X] in
theorem extend_old {g : Fin b → X} (cb : c < b)
    (fix : ∀ a : Fin b, a.val < c → g a = f a.val) :
    extend f g c (old c b x) = f x := by
  by_cases l : x < c
  · rw [old_lt l,extend_new (l.trans cb)]
    exact fix _ l
  rw [old_ge (le_of_not_gt l),extend,dif_neg (by omega : ¬x+(b-c)<b),Nat.add_sub_cancel]

theorem Inc.extend {g : Fin b → X} (a : Inc n f) (cb : c < b) (gs : StrictMono g)
    (bd : ∀ j, g j < f c) :
    Inc (n+(b-c)) (Fair.extend f g c) := by
  intro i j ij jn
  by_cases jb : j < b
  · rw [extend_new jb,extend_new (ij.trans jb)]
    exact gs ij
  have jn' : j-(b-c) < n := by omega
  rw [Fair.extend,Fair.extend,dif_neg jb]
  split
  · exact (bd _).trans_le (a.mono (by omega) jn')
  · exact a (by omega) jn'

structure Reads (W : Bands K r X) (n : Nat) (A : Facts K) (f : Nat → X) : Prop where
  inc : Inc n f
  facts : ∀ ⦃i q x y⦄, A i q x y → W.R i (mapKey f q) (f x) (f y)

theorem seed_reads (W : Bands K r X) : ∃ f, Reads W 2 (seed K r) f := by
  let f := fun i : Nat => if i = 0 then W.p else W.E
  have inc : Inc 2 f := by
    intro i j ij jn
    rw [show i = 0 by omega,show j = 1 by omega]
    exact W.lt
  refine ⟨f,inc,?_⟩
  rintro i q x y ⟨ir,h,rfl,rfl⟩
  exact W.start ir (inc.fits h (by decide))

end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Inc.extend

