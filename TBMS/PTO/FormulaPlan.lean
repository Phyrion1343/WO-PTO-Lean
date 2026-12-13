import OneYTruth.ACA.GeoOrbit

/-! Pure arithmetic observations used to embed the fair order. Every
stage has an active event, so no stuttering case is necessary. The
edge relation of a plan takes a dummy argument at slot p.
All arities and finite maps live in the number sort. -/
namespace TBMS.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo

variable {N : Type} [LinearOrder N] [Zero N] (A : Plan N)
  (S : N → N) (rd : N → N → N) (Q : N → N → Prop)

def Recover (t i a b : N) : Prop :=
  (∃ j, (i = j ∨ Q i j) ∧ A.edge t j 0 a b) ∨
  (∃ z, A.edge t i 0 a z ∧ A.edge t i 0 z b) ∨
  (a = A.pos t 0 ∧ b = A.pos t (S 0))

structure Fire (t c u θ d : N) : Prop where
  cut : c < u
  valid : u < A.width t
  pay : A.edge t θ 0 c u
  same : ∀ i, i < c → rd d i = i
  after : ∀ i, ¬ i < u → i < A.width (S t) → ¬ rd d i < c ∧ rd d i < A.width t
  sorted : ∀ i j, ¬ i < u → i < j → j < A.width (S t) → rd d i < rd d j
  named : ∀ i, i < A.width t →
    Plan.Fixed c u (A.pos (S t) i) ∧ rd d (A.pos (S t) i) = A.pos t i
  recover : ∀ i p x y, A.edge (S t) i p x y →
    (y < u ∧ A.edge t i 0 x y) ∨
    (y = u ∧ x < u ∧ rd d u = c ∧ A.edge t i 0 x u ∧ Q i θ) ∨
    (Plan.Fixed c u x ∧ Plan.Fixed c u y ∧ Recover A S Q t i (rd d x) (rd d y))

structure Valid (L : N → N → Prop) : Prop where
  seed : A.width 0 = S (S 0)
  pos0 : A.pos 0 0 = 0
  pos1 : A.pos 0 (S 0) = S 0
  shape : ∀ t l p x y, A.edge t l p x y → l < A.width t ∧ x < y ∧ y < A.width t
  born : ∀ i, ∃ t, i < A.width t
  mono : ∀ s t, ¬ t < s → ¬ A.width t < A.width s
  slot : ∀ t i, i < A.width t → A.pos t i < A.width t
  order : ∀ t i j, i < A.width t → j < A.width t → L i j → A.pos t i < A.pos t j
  step : ∀ t, ∃ c u θ d, Fire A S rd Q t c u θ d

end TBMS.PTO.Sentence.Local


