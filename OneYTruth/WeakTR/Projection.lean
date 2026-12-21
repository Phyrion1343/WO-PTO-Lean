import OneYTruth.WeakTR.Plate

/-! The finite copying algorithm gives the original graph, also at seams and lifted contour rows. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

open Plate
structure Projects (u : Plate) (M : RootGeometry.RowMountain) : Prop where
  top : ∀ x, levelTop u x = M.height x
  parent : ∀ r x, leg u r x = (M.row r).parent x

structure Input (u : Plate) (a : Row) (C : CopyCoordinates.Context) : Prop where
  ok : Represents (data u) a (C.x+1)
  endCol : last u = C.x
  rootCol : y u = C.y

namespace Input
variable {u : Plate} {a : Row} {C : CopyCoordinates.Context} (i : Input u a C)
include i

theorem source (x) : src u x = C.source x := by
  simp only [src,span,i.rootCol,i.endCol,CopyCoordinates.Context.source,CopyCoordinates.Context.length]
theorem num (x) : block u x = C.block x := by
  simp only [block,span,i.rootCol,i.endCol,CopyCoordinates.Context.block,CopyCoordinates.Context.length]
theorem disp (x) : offset u x = C.block x * C.length := by
  rw [offset,i.num,span,i.endCol,i.rootCol]; rfl
theorem shift (r x) :
    translated u r x = ((rows a r).forest.parent (C.source x)).map (C.parentCopy (C.block x)) := by
  rw [translated,original,i.source,(i.ok.rows _).edges _ (Nat.lt_succ_of_le (C.source_bounds x).2)]
  simp only [i.rootCol,i.disp]
  rfl
theorem foot_eq : foot u = height a C.y := by
  rw [foot,i.rootCol,i.ok.peak (Nat.lt_succ_of_lt C.root_lt_last)]
theorem lift_eq (x) : liftBy u x = C.block x * (height a C.x-height a C.y) := by
  rw [liftBy,i.num,i.endCol,i.ok.peak (Nat.lt_succ_self _),i.foot_eq]
theorem cone_eq (x) : cone u x ↔ height a C.y ≤ height a (C.source x) ∧
    (rows a (height a C.y)).forest.root (C.source x) = C.y := by
  have t := Nat.lt_succ_of_le (C.source_bounds x).2
  rw [cone,i.foot_eq,i.source,i.rootCol,i.ok.peak t,root_eq (i.ok.rows _).edges t]

theorem source_height (x) : peak (data u) (src u x) = height a (C.source x) := by
  rw [i.source,i.ok.peak (Nat.lt_succ_of_le (C.source_bounds x).2)]
theorem source_parent (r x) :
    original u r (src u x) = (rows a r).forest.parent (C.source x) := by
  rw [original,i.source,(i.ok.rows _).edges _ (Nat.lt_succ_of_le (C.source_bounds x).2)]
theorem root_parent (r) : original u r (y u) = (rows a r).forest.parent C.y := by
  rw [original,i.rootCol,(i.ok.rows _).edges _ (Nat.lt_succ_of_lt C.root_lt_last)]

theorem lower (l : level u < active u) (D : LowerCopy.Context) (e : D.coordinates = C)
    (pos : ∀ x, 0 < a.value x) (m : D.mountain = mountain a pos) :
    Projects u D.toRowMountain := by
  constructor
  · intro x
    change levelTop u x = D.height x
    rw [levelTop,if_pos l,i.endCol,LowerCopy.Context.height,e]
    by_cases h : x ≤ C.x
    · rw [if_pos h,if_pos h,i.ok.peak (Nat.lt_succ_of_le h),m]
      rfl
    simp only [if_neg h,i.lift_eq,i.source_height,i.cone_eq,LowerCopy.Context.InCone,
      LowerCopy.Context.floor,LowerCopy.Context.rise,RootGeometry.RowMountain.rootAt,m,e,mountain]
  · intro r x
    change leg u r x = D.parent r x
    rw [leg,if_pos l,i.endCol,LowerCopy.Context.parent,e]
    by_cases h : x ≤ C.x
    · rw [if_pos h,if_pos h,original,(i.ok.rows _).edges _ (Nat.lt_succ_of_le h),m]
      rfl
    simp only [if_neg h,i.lift_eq,i.foot_eq,i.source_parent,i.shift,i.cone_eq,i.disp,
      LowerCopy.Context.InCone,LowerCopy.Context.floor,LowerCopy.Context.rise,
      RootGeometry.RowMountain.rootAt,m,e,mountain]

theorem terminal (l : level u = active u) (D : TerminalCopy.Context) (e : D.coordinates = C)
    (pos : ∀ x, 0 < a.value x) (m : D.mountain = mountain a pos) (t : cut u = D.level) :
    Projects u D.toRowMountain := by
  constructor
  · intro x
    change levelTop u x = D.height x
    rw [levelTop,if_neg (not_lt_of_ge l.ge),i.endCol,TerminalCopy.Context.height,e]
    by_cases h : x < C.x
    · rw [if_pos h,if_pos h,i.ok.peak (Nat.lt_succ_of_lt h),m]
      rfl
    rw [if_neg h,if_neg h,i.source_height,i.foot_eq,i.source,m]
    rfl
  · intro r x
    change leg u r x = D.parent r x
    rw [leg,if_neg (not_lt_of_ge l.ge),i.endCol,TerminalCopy.Context.parent,e]
    by_cases h : x < C.x
    · rw [if_pos h,if_pos h,original,(i.ok.rows _).edges _ (Nat.lt_succ_of_lt h),m]
      rfl
    rw [if_neg h,if_neg h,i.root_parent,i.shift,t,i.source,m]
    rfl

theorem apex_eq (D : OrdinaryCopy.Context) (e : D.coordinates = C) (x : ℕ) :
    apex u x = D.copyValue (topValue a) x := by
  have h : origin u x = D.source0 x := by
    simp only [origin,span,i.rootCol,i.endCol,OrdinaryCopy.Context.source0,e,
      CopyCoordinates.Context.length]
  have b := D.source0_bounds x
  rw [e] at b
  rw [apex,h,i.ok.tip (Nat.lt_succ_of_lt b)]
  rfl
end Input
#print axioms Input.lower
#print axioms Input.terminal

end OneY.WeakTR.Chart
