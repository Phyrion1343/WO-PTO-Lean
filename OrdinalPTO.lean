import TBMS.PTO
import OneYTruth.ACA
import OneYTruth.OmegaPTO
import OneYTruth.Gap
import OneYTruth.BareGap
import OneYTruth.WeakTR
/-!
# WO proof-theoretic ordinals
Arithmetic schemes, finite thin Gap theories and weak Π²₀-TR₀ are compared
with the generated orders in the respective source modules.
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

open OmegaY.PTO.Gap.Original in
/-- Each positive dimension is strictly below weak ω-Y. Their WO ordinals
have supremum weak ω-Y, and dimension one already exceeds 1-Y. -/
theorem gap_ordinals :
    type OneY.Numeric.GeneratedLt < G 1 (by decide) ∧
    (∀ k : ℕ, ∀ p : 0 < k, G k p < OmegaY.PTO.omegaType) ∧
    (⨆ k : {k : ℕ // 0 < k}, G k.val k.property) = OmegaY.PTO.omegaType :=
  ⟨one_y_lt_G1, fun k p => (dimension_bounds k p).2, positive_sup⟩

open OmegaY.PTO.Gap.Thin.Bare in
/-- The positive finite bare cutoffs have exactly the ranks of
the seeds [1,n+2]. Their supremum is the whole generated 1-Y order. -/
theorem bare_gap_ordinals :
    (∀ n : ℕ, 0 < n → (seedWord (n+1)).val.values = [1,n+2] ∧
      pto (minus n) = OneY.PairPTO.rho (seedWord (n+1)) ∧ pto (plus n) = OneY.PairPTO.rho (seedWord (n+1))) ∧
    (⨆ k : ℕ, pto (minus (k+1))) = type OneY.Numeric.GeneratedLt ∧
    (⨆ k : ℕ, pto (plus (k+1))) = type OneY.Numeric.GeneratedLt :=
  ⟨fun _ h => bare_cutoff h, finite_sup⟩

open OneY.WeakTR in
/-- Weak Π²₀-TR₀ with and without a global well-order of the reals. -/
theorem weak_tr_ordinals :
    point.val.values = [1,3,4,2,5,8,10,4,9,14,17,10] ∧
    OneY.WeakTR.Source.pto true = OneY.PairPTO.rho point ∧
    OneY.WeakTR.Source.pto false = OneY.PairPTO.rho point :=
  theta_exact

end OrdinalPTO

#print axioms OrdinalPTO.exact_ordinals
#print axioms OrdinalPTO.exact_ordinals_strong
#print axioms OrdinalPTO.comparison
#print axioms OrdinalPTO.gap_ordinals
#print axioms OrdinalPTO.bare_gap_ordinals
#print axioms OrdinalPTO.weak_tr_ordinals
#print axioms TBMS.PTO.finite_sup
#print axioms OneY.PairPTO.ACA.Second.strict_below
#print axioms OmegaY.PTO.descendants_exact
#print axioms OmegaY.PTO.rank_calibration

