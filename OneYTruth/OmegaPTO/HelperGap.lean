import OneYTruth.OmegaPTO.HelperReserve

namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion

theorem gap {F : Frame} (n : F.Normal) {x y : Fin F.width}
    (p : Path F floorRow x y) (o : Occurs F y secondRow) :
    F.value (bottom n x)+1 < F.value (bottom n y) := by
  cases p with
  | step a e =>
    exact lt_of_le_of_lt (Nat.succ_le_of_lt (a.bottom_segment n).smaller)
      ((Path.one e).bottom_segment n).smaller
  | one e =>
    obtain ⟨u,v,c,d,a,b⟩ := e
    obtain ⟨bu,bv⟩ := parent_below n a b
    have eu := bu.unique (bottom_below n y) n.toOrdered d.symm
    have ev := bv.unique (bottom_below n x) n.toOrdered c.symm
    rw [eu,ev] at a
    rw [eu] at b
    obtain ⟨z,cz,_,hz⟩ := o
    have low : F.height (bottom n y) < F.height z := by
      rw [hz,bottom_height]
      exact (Row.lt_bump 1 0).trans (Row.lt_bump _ 0)
    obtain ⟨t,ht,_⟩ := upper_in_column n.toOrdered cz.symm low
    have rt : Real t := by unfold Real; rw [(upper_spec ht).2]; omega
    obtain ⟨q,hq,val,_⟩ := upper_values n (bottom_below n y).real ht
    rw [a] at hq
    cases Option.some.inj hq
    have high : F.height t < F.height z := by
      rw [← aboveHeight_of_upper ht,b,hz]
      exact Row.lt_bump _ 0
    obtain ⟨u,hu,_⟩ := upper_in_column n.toOrdered ((upper_spec ht).1.trans cz.symm) high
    obtain ⟨_,_,_,_,lt⟩ := upper_values n rt hu
    have ru : Real u := by unfold Real; rw [(upper_spec hu).2]; omega
    have := n.real_positive u ru
    omega

end OmegaY.PTO.Helpers
