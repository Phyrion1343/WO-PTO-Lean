import TBMS.PTO.Landing
import TBMS.PTO.FairStage
import YesMetaZFC.BMS.Lemma25

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS Fair
noncomputable section
variable {M : HeightModel} {x y : Expr} {a b c z : Nat} {t u : Ordinal}
variable {A : ValidArray} (C : ExpansionContext A) {i : Nat}

theorem untrim {B : BMSArray} (e : isAncestor (trimZeroRows B) i a b = true) :
    isAncestor B i a b = true := by
  obtain ⟨_,_,_,hb,h⟩ := ancestor_entries_lt e
  have f := row_lt_trimHeight_of_entry?_eq_some_of_ne_zero hb (by omega)
  rw [trimHeight_trimZeroRows] at f
  rwa [isAncestor_trimZeroRows_of_lt _ f] at e

theorem front (l : b < C.lastIndex) (e : isAncestor A.raw i a b = true) :
    isAncestor (A.expand 1).raw i a b = true := by
  have f := (C.isAncestor_expandRaw_eq_of_lt_lastIndex 1 i (ancestor:=a) l).trans e
  obtain ⟨_,_,_,hb,h⟩ := ancestor_entries_lt f
  have r := row_lt_trimHeight_of_entry?_eq_some_of_ne_zero hb (by omega)
  rwa [C.isAncestor_expand_eq_original_of_lt_lastIndex 1 i r l]

theorem shift_edge (l : b < C.lastIndex) (e : isAncestor A.raw i a b = true) :
    isAncestor (A.expand 1).raw i (old C.parentColumn C.lastIndex a)
      (old C.parentColumn C.lastIndex b) = true := by
  have ab := isAncestor_lt e
  have f := front C l e
  by_cases g : b < C.parentColumn
  · rwa [old_lt (ab.trans g),old_lt g]
  have hb : b - C.parentColumn < C.blockLength := by unfold ExpansionContext.blockLength; omega
  have eq (j) (h : C.parentColumn ≤ j) :
      C.copyPosition 0 (j-C.parentColumn) = j ∧
      C.copyPosition 1 (j-C.parentColumn) = old C.parentColumn C.lastIndex j := by
    simp only [ExpansionContext.copyPosition,ExpansionContext.copyStart,ExpansionContext.blockLength,
      old_ge h,zero_mul,one_mul]
    omega
  by_cases q : a < C.parentColumn
  · have r := C.good_to_copy_all_rows 1 i q hb
    rw [(eq b (by omega)).1,(eq b (by omega)).2] at r
    rw [old_lt q,←r]
    exact f
  have ha : a - C.parentColumn < C.blockLength := by unfold ExpansionContext.blockLength; omega
  have r := C.inside_copy_all_rows 1 i ha hb
  rw [(eq a (by omega)).1,(eq b (by omega)).1,(eq a (by omega)).2,(eq b (by omega)).2] at r
  rwa [←r]

theorem across (l : i < C.maximalRow) (e : isAncestor A.raw i a C.lastIndex = true) :
    isAncestor (A.expand 1).raw i a C.lastIndex = true := by
  have r := anc_lower l.le (direct_parent_isAncestor C.parent_eq)
  have cz := isAncestor_lt r
  by_cases g : a < C.parentColumn
  · have t := (ancestor_of_common_target_of_le e r g.le).resolve_left g.ne
    have f := shift_edge C cz t
    rwa [old_lt g,old_cut cz] at f
  have az := isAncestor_lt e
  have h : a - C.parentColumn < C.blockLength := by unfold ExpansionContext.blockLength; omega
  have p := C.previous_to_next_all_rows (show 0<1 by decide) i l h
  simp only [ExpansionContext.copyPosition,ExpansionContext.copyStart,ExpansionContext.blockLength,
    Nat.sub_self,zero_mul,one_mul,Nat.add_zero,Nat.add_sub_of_le (le_of_not_gt g),
    Nat.add_sub_of_le cz.le] at p
  rwa [←p]

end
end TBMS.PTO

