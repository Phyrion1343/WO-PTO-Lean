import OneYTruth.ACA.GeoOrbit

/-! Pure arithmetic observations used to embed the fair order. Every
stage has an active event, so no stuttering case is necessary. The
edge relation of a plan takes a code of a key in physical coordinates.
All arities and finite maps live in the number sort. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo

variable {N : Type} [LinearOrder N] [Zero N] (A : Plan N)
  (S : N → N) (rd : N → N → N) (K : N)

def Smaller (a b : N) : Prop :=
  ∃ v, S v = a ∧ (0 = b ∨ ∃ w, S w = b ∧ v < w)

def Fits (p x : N) : Prop :=
  ∀ i, i < K → (0 = rd p i ∨ ∃ v, S v = rd p i ∧ ¬ x < v) ∧
    ∀ j, j < i → ¬ Smaller S (rd p i) (rd p j)

def Earlier (p q : N) : Prop :=
  ∃ i, i < K ∧ Smaller S (rd p i) (rd q i) ∧ ∀ j, j < i → rd p j = rd q j

def Below (p q : N) : Prop :=
  Earlier S rd K p q ∨ ∀ i, i < K → rd p i = rd q i

def FromOld (c u d p q : N) : Prop :=
  ∀ i, i < K → (0 = rd p i ∧ 0 = rd q i) ∨
    ∃ v, S v = rd p i ∧ Plan.Fixed c u v ∧ S (rd d v) = rd q i

structure Fire (t c u θ k d : N) : Prop where
  cut : c < u
  valid : u < A.width t
  pay : A.edge t k θ c u
  same : ∀ i, i < c → rd d i = i
  after : ∀ i, ¬ i < u → i < A.width (S t) → ¬ rd d i < c ∧ rd d i < A.width t
  sorted : ∀ i j, ¬ i < u → i < j → j < A.width (S t) → rd d i < rd d j
  named : ∀ i, i < A.width t →
    Plan.Fixed c u (A.pos (S t) i) ∧ rd d (A.pos (S t) i) = A.pos t i
  copy : ∀ l p x y, A.edge (S t) l p x y → y < u → A.edge t l p x y
  recover : ∀ l p x y, A.edge (S t) l p x y → ¬ y < u →
    (Plan.Fixed c u x ∧ ∃ v q, Fits S rd K v x ∧ Below S rd K p v ∧
      FromOld S rd K c u d v q ∧ A.edge t l q (rd d x) (rd d y)) ∨
    (y = u ∧ x < u ∧ rd d u = c ∧ A.edge t l p x u ∧
      (l < k ∨ (l = k ∧ Earlier S rd K p θ)))

structure Valid (r : N) (L : N → N → Prop) : Prop where
  seed : A.width 0 = S (S 0)
  shape : ∀ t l p x y, A.edge t l p x y → l < r ∧ Fits S rd K p x ∧ x < y ∧ y < A.width t
  born : ∀ i, ∃ t, i < A.width t
  mono : ∀ s t, ¬ t < s → ¬ A.width t < A.width s
  slot : ∀ t i, i < A.width t → A.pos t i < A.width t
  order : ∀ t i j, i < A.width t → j < A.width t → L i j → A.pos t i < A.pos t j
  step : ∀ t, ∃ c u θ k d, Fire A S rd K t c u θ k d

end OmegaY.PTO.Sentence.Local
