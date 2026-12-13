import TBMS.PTO.MatrixDescent
import ZeroY.Dynamics.Equivalence

/-! Relate the bound on actual BMS descent to the usual zero-padded
lexicographic order and the existing generated 0-Y equivalence. -/
namespace TBMS.PTO.Matrix
open YesMetaZFC.BMS StabilityFrame Ordinal

theorem lex_eq : ZeroY.BMS.GeneratedMatrixLt = GeneratedStrictDescent := by
  funext A B
  apply propext
  refine ⟨?_,ZeroY.BMS.matrixLt_of_generatedStrictDescent⟩
  intro e
  by_contra p
  have ne : ¬ GeneratedStrictDescent B A := fun q =>
    ZeroY.MatrixLt.asymm e (ZeroY.BMS.matrixLt_of_generatedStrictDescent q)
  have ab := wo.trichotomous A B p ne
  subst B
  exact ZeroY.MatrixLt.irrefl _ e

instance lexWO : IsWellOrder GeneratedArray ZeroY.BMS.GeneratedMatrixLt := by
  rw [lex_eq]; exact wo

theorem lex_lt : type ZeroY.BMS.GeneratedMatrixLt < Tower.delta := by
  have e : type ZeroY.BMS.GeneratedMatrixLt = type GeneratedStrictDescent := by
    exact Ordinal.type_eq.mpr ⟨⟨Equiv.refl _,by intro x y; rw [lex_eq]; rfl⟩⟩
  exact e.trans_lt bms_lt

def zeroIso : ZeroY.YGeneratedLt ≃r ZeroY.BMS.GeneratedMatrixLt :=
  let e := ZeroY.generatedOrderIso
  ⟨⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩,fun {x y} => e.rel_iff x y⟩

instance zeroWO : IsWellOrder ZeroY.YGeneratedExpr ZeroY.YGeneratedLt :=
  zeroIso.toRelEmbedding.isWellOrder

theorem zero_lt : type ZeroY.YGeneratedLt < Tower.delta :=
  zeroIso.ordinalType_congr.trans_lt lex_lt

end TBMS.PTO.Matrix
#print axioms TBMS.PTO.Matrix.lex_lt
#print axioms TBMS.PTO.Matrix.zero_lt
