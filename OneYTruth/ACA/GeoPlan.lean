import OneYTruth.ACA.GeoPairSemantics

/-! The sparse stage plan records only primitive numerical observations.
The two maps in the transition are local arithmetic witnesses, independent
of any proposed reflection pair. -/
namespace OneY.PairPTO.ACA.Geo

structure Plan (N : Type) where
  width : N → N
  pos : N → N → N
  edge : N → N → N → N → N → Prop

namespace Plan
variable {N : Type} [LinearOrder N] [Zero N] (A : Plan N)

/-- The active triangle is read in physical coordinates. -/
def Fixed (c u x : N) : Prop := x < c ∨ ¬ x < u

structure Fire (S : N → N) (entry : N → N → N) (t c u θ k d : N) : Prop where
  cut : c < u
  valid : u < A.width t
  pay : A.edge t k θ c u
  same : ∀ i, i < c → entry d i = i
  after : ∀ i, ¬ i < u → i < A.width (S t) →
    ¬ entry d i < c ∧ entry d i < A.width t
  sorted : ∀ i j, ¬ i < u → i < j → j < A.width (S t) → entry d i < entry d j
  named : ∀ i, i < A.width t →
    Fixed c u (A.pos (S t) i) ∧ entry d (A.pos (S t) i) = A.pos t i
  copy : ∀ l p x y, A.edge (S t) l p x y → y < u → A.edge t l p x y
  recover : ∀ l p x y, A.edge (S t) l p x y → ¬ y < u →
    (Fixed c u x ∧ ∃ q, ¬ q < p ∧ q < A.width (S t) ∧ Fixed c u q ∧
      A.edge t l (entry d q) (entry d x) (entry d y)) ∨
    (y = u ∧ x < u ∧ entry d u = c ∧ A.edge t l p x u ∧ (l < k ∨ (l = k ∧ p < θ)))

structure Valid (S : N → N) (entry : N → N → N)
    (L : N → N → Prop) (layer : N → Prop) : Prop where
  seed : A.width 0 = S (S 0)
  shape : ∀ t l p x y, A.edge t l p x y →
    layer l ∧ ¬ x < p ∧ x < y ∧ y < A.width t
  born : ∀ i, ∃ t, i < A.width t
  mono : ∀ s t, ¬ t < s → ¬ A.width t < A.width s
  slot : ∀ t i, i < A.width t → A.pos t i < A.width t
  order : ∀ t i j, i < A.width t → j < A.width t → L i j → A.pos t i < A.pos t j
  step : ∀ t, (A.width (S t) = A.width t ∧
    (∀ i, i < A.width t → A.pos (S t) i = A.pos t i) ∧
    (∀ l p x y, A.edge (S t) l p x y → A.edge t l p x y)) ∨
    ∃ c u θ k d, A.Fire S entry t c u θ k d

structure Effective (B : Plan Nat) : Prop where
  width : Primrec B.width
  pos : Primrec₂ B.pos
  edge : PrimrecPred (fun z : Nat × Nat × Nat × Nat × Nat =>
    B.edge z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

structure Internal (B : Plan N) (M : Model N) : Prop where
  width : Fn M B.width
  pos : ∀ {f g}, Fn M f → Fn M g → Fn M (fun i => B.pos (f i) (g i))
  edge : ∀ {f g h j k}, Fn M f → Fn M g → Fn M h → Fn M j → Fn M k →
    Ad M (fun i => B.edge (f i) (g i) (h i) (j i) (k i))

end Plan
end OneY.PairPTO.ACA.Geo
