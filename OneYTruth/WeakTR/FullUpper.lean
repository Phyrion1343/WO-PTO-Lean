import OneYTruth.WeakTR.Elimination
import OneYTruth.WeakTR.WeakUpper

/-! The upper bound includes the axiom asserting that the reals admit a global well-order. -/
namespace OneY.WeakTR
open PairPTO

theorem full_upper : Source.pto true ≤ rho point :=
  Source.same_pto.le.trans Run.Value.no_choice_upper

#print axioms full_upper

end OneY.WeakTR
