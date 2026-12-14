import OneYTruth.Gap.GOneTransfer
import OneYTruth.Gap.GOneRead
import OneYTruth.Gap.GOneCalc

/-!
# 1-Y is strictly below the WO ordinal of G₁

External dimension one is internal index zero. The dimension count, the
outer exhaustion axiom and the quantifier over internal certificate
bounds are unchanged. The strict witness uses the pair presentation
and its cofinality theorem for the original generated 1-Y order.
-/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

theorem G1_pairs : Derives outer (Defined.axioms true 0) (tr GOneCalc.statement) := by
  apply pair_of_read
  intro U V H A N T R F h law mix hc rep rows
  exact GOneRead.witness F h law mix hc rep rows

theorem G1_witness :
    ∃ P : Presentation, NoSearch P.index ∧ proves 0 (Declared.ofFull P) ∧
      Ordinal.type OneY.Numeric.GeneratedLt < P.otp := by
  refine witness_of_pair ?_ G1_pairs
  intro N _ W D m v S L code r
  exact GOneCalc.block_induction m v S L code r

theorem one_y_lt_primitive_G1 :
    Ordinal.type OneY.Numeric.GeneratedLt < programPTO (fun P => NoSearch P.index) 0 := by
  obtain ⟨P,h,p,l⟩ := G1_witness
  have b : BddAbove (selected (fun Q => NoSearch Q.index) 0) := by
    refine ⟨pto 0,?_⟩
    rintro _ ⟨Q,_,q,rfl⟩
    exact (Declared.full_le Q).trans (rank_le q)
  exact l.trans_le (le_csSup b ⟨P,h,p,rfl⟩)

theorem one_y_lt_G1 : Ordinal.type OneY.Numeric.GeneratedLt < G 1 (by decide) :=
  one_y_lt_primitive_G1.trans_le (program_le _ 0)

theorem G1_interval :
    Ordinal.type OneY.Numeric.GeneratedLt < G 1 (by decide) ∧
    G 1 (by decide) < omegaType :=
  ⟨one_y_lt_G1,G1_lt_omega⟩

theorem seed_lt_G1 : b 2 < G 1 (by decide) := by
  rw [rank_calibration.2]
  exact one_y_lt_G1

#print axioms G1_pairs
#print axioms G1_witness
#print axioms one_y_lt_primitive_G1
#print axioms one_y_lt_G1
#print axioms G1_interval
#print axioms seed_lt_G1
end OmegaY.PTO.Gap.Original
