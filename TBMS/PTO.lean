import TBMS.PTO.Advance
import TBMS.PTO.NativeUpper
import TBMS.PTO.FairBMS
import TBMS.PTO.Fragments
import TBMS.PTO.MatrixLex
import TBMS.PTO.FormulaPR

/-! Exact WO-PTO of the ordinary self-iterated transfinite Bashicu matrix.
The order on standard expressions is the literal recursive comparison.
The added sentences are an external scheme, with index n denoting H_(n+1).
-/
namespace TBMS.PTO
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Second Calibration

/-- Both inequalities use native FS steps on stored expressions. -/
theorem native_delta : tbmsType = Tower.delta :=
  le_antisymm native_upper Fair.native_lower

theorem exact_wo_pto :
    type Before = woPTO aca₀ Sentence.theory :=
  native_delta.trans Sentence.exact_delta.1.symm

theorem exact_wo_pto_strong :
    type Before = woPTO strongBase Sentence.theory :=
  native_delta.trans Sentence.exact_delta.2.symm

theorem exact_sup :
    type Before = ⨆ d, type (Tower.rel d) := native_delta

theorem bms_tbms_oneY :
    type ZeroY.BMS.GeneratedMatrixLt < type Before ∧ type Before < type OneY.Numeric.GeneratedLt :=
  ⟨Matrix.lex_lt.trans_eq native_delta.symm,native_delta.trans_lt Tower.strict_below_oneY⟩

theorem zeroY_tbms : type ZeroY.YGeneratedLt < type Before :=
  Matrix.zero_lt.trans_eq native_delta.symm

theorem strict_bounds :
    seedRank 2 < type Before ∧ type Before < type OneY.Numeric.GeneratedLt :=
  ⟨Tower.bms_lt.trans_eq native_delta.symm,native_delta.trans_lt Tower.strict_below_oneY⟩

theorem finite_sup :
    type Before = ⨆ d, woPTO aca₀ {Sentence.scheme d} :=
  native_delta.trans Sentence.sup_fragments.1.symm

theorem epsilon : ω ^ tbmsType = tbmsType := by rw [native_delta,Tower.fixed]

def ClosedAboveOmega (d : Ordinal.{0}) : Prop :=
  ω < d ∧ ∀ L : Nat → Nat → Prop, ∀ [_w : IsWellOrder Nat L],
    type L < d → ∃ w' : IsWellOrder Nat (Fair.Lt L), @type _ _ w' < d

theorem least_closed : IsLeast {d | ClosedAboveOmega d} tbmsType := by
  rw [native_delta]
  exact ⟨⟨Tower.omega_lt,fun L _ h => Tower.closed L h⟩,fun _ h => Tower.least h.1 h.2⟩

end TBMS.PTO

#print axioms TBMS.PTO.exact_wo_pto
#print axioms TBMS.PTO.exact_wo_pto_strong
#print axioms TBMS.PTO.native_delta
#print axioms TBMS.PTO.exact_sup
#print axioms TBMS.PTO.strict_bounds
#print axioms TBMS.PTO.epsilon
#print axioms TBMS.PTO.least_closed
#print axioms TBMS.PTO.Sentence.scheme_audit
#print axioms TBMS.PTO.Sentence.standard_truth
#print axioms TBMS.PTO.Sentence.scheme_pr
#print axioms TBMS.PTO.Sentence.theory_membership
#print axioms TBMS.standard_wellOrder

#print axioms TBMS.PTO.bms_tbms_oneY
#print axioms TBMS.PTO.zeroY_tbms
#print axioms TBMS.PTO.finite_sup
#print axioms TBMS.PTO.Sentence.bridge
#print axioms TBMS.PTO.Sentence.down
