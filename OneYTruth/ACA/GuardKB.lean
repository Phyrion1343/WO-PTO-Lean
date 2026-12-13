import OneYTruth.ACA.GeoNumbers

/-! The guarded Kleene–Brouwer relation, including inactive codes and ties. -/
namespace OneY.PairPTO.ACA.Geo.GuardKB

variable {N : Type} [LinearOrder N]

def Lt (valid : N → Prop) (len : N → N) (digit : N → N → N) (x y : N) : Prop :=
  (¬valid x ∧ (valid y ∨ x < y)) ∨ (valid x ∧ valid y ∧
   ((∃ k, k < len x ∧ k < len y ∧ (∀ i, i < k → digit x i = digit y i) ∧ digit x k < digit y k) ∨
   ((∀ i, i < len y → digit x i = digit y i) ∧ (len y < len x ∨ len x = len y ∧ x < y))))

end OneY.PairPTO.ACA.Geo.GuardKB

