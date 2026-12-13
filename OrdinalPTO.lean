import TBMS.PTO
import OneYTruth.ACA
import OneYTruth.OmegaPTO

/-!
# WO proof-theoretic ordinals of TBMS, 1-Y and weak-magma ω-Y

All schemes are external families of sentences. The orders being
measured are the generated orders in the respective source modules.
-/
namespace OrdinalPTO
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

/-- Four theories calibrate three generated orders. -/
theorem exact_ordinals :
    woPTO aca₀ TBMS.PTO.Sentence.theory = type TBMS.PTO.Before ∧
    woPTO aca₀ pairAxioms = type OneY.Numeric.GeneratedLt ∧
    woPTO aca₀ geometricAxioms = type OneY.Numeric.GeneratedLt ∧
    woPTO aca₀ OmegaY.PTO.unionTheory = OmegaY.PTO.omegaType :=
  ⟨TBMS.PTO.exact_wo_pto.symm, oneY_pto.1, oneY_pto.2, OmegaY.PTO.omega_exact.2.symm⟩

/-- Require proofs of total Boolean comparison and strict linearity as well. -/
theorem exact_ordinals_strong :
    woPTO strongBase TBMS.PTO.Sentence.theory = type TBMS.PTO.Before ∧
    woPTO strongBase pairAxioms = type OneY.Numeric.GeneratedLt ∧
    woPTO strongBase geometricAxioms = type OneY.Numeric.GeneratedLt ∧
    woPTO strongBase OmegaY.PTO.unionTheory = OmegaY.PTO.omegaType :=
  ⟨TBMS.PTO.exact_wo_pto_strong.symm, oneY_strong_pto.1, oneY_strong_pto.2,
    OmegaY.PTO.omega_exact_strong.2.symm⟩

/-- The rank of [1,4] in weak ω-Y is the entire order type of 1-Y. -/
theorem comparison :
    type ZeroY.YGeneratedLt = type ZeroY.BMS.GeneratedMatrixLt ∧
    type ZeroY.BMS.GeneratedMatrixLt < type TBMS.PTO.Before ∧
    type TBMS.PTO.Before < type OneY.Numeric.GeneratedLt ∧
    type OneY.Numeric.GeneratedLt < OmegaY.PTO.omegaType :=
  ⟨TBMS.PTO.Matrix.zeroIso.ordinalType_congr, TBMS.PTO.bms_tbms_oneY.1,
    TBMS.PTO.bms_tbms_oneY.2,
    OmegaY.PTO.rank_calibration.2.symm.trans_lt (OmegaY.PTO.rho_lt (OmegaY.PTO.root 2))⟩

end OrdinalPTO

#print axioms OrdinalPTO.exact_ordinals
#print axioms OrdinalPTO.exact_ordinals_strong
#print axioms OrdinalPTO.comparison
#print axioms TBMS.PTO.finite_sup
#print axioms OneY.PairPTO.ACA.Second.strict_below
#print axioms OmegaY.PTO.descendants_exact
#print axioms OmegaY.PTO.rank_calibration

