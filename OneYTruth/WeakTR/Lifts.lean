import OneYTruth.WeakTR.Cells

/-! Certificates for lifted rows coming from the contour of a lower layer. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

open LowerCopy
variable {C : Context} {s t x k : ℕ} {a : ZeroY.Expr} {K d y : ℕ}

theorem cone_next (c : C.InCone t) (p : (C.mountain.row C.floor).parent s = some t) :
    C.InCone s :=
  ⟨(C.mountain.parent_source p).le,((C.mountain.row C.floor).root_of_parent_some p).trans c.2⟩

abbrev lowerCtx (h : Hit a K d y) (k : ℕ) (l : k < K) := badAtLowerContext (word a) h l

theorem cone_height (h : Hit a K d y) (k x s : ℕ) (l : k < K)
    (c : (lowerCtx h k l).InCone s)
    (lt : a.values.length-1 < x) (src : (lowerCtx h k l).coordinates.source x = s) :
    (expandedMountain (word a) h k).height x =
    (lowerCtx h k l).mountain.height s + (lowerCtx h k l).coordinates.block x * (lowerCtx h k l).rise := by
  simp only [expandedMountain,dif_pos l]
  let C := lowerCtx h k l
  change C.height x = _
  unfold Context.height
  rw [if_neg (Nat.not_le.mpr (show C.coordinates.x < x from lt))]
  dsimp only
  rw [show C.coordinates.source x = s from src,if_pos c]

theorem cone_parent (h : Hit a K d y) (k q x s : ℕ) (l : k < K)
    (c : (lowerCtx h k l).InCone s)
    (lt : a.values.length-1 < x) (src : (lowerCtx h k l).coordinates.source x = s) :
    let C := lowerCtx h k l
    let b := C.coordinates.block x
    ((expandedMountain (word a) h k).row q).parent x =
      if C.floor ≤ q then
        if q < C.floor+b*C.rise then
          ((C.mountain.row C.floor).parent s).map (fun p => p+b*C.coordinates.length)
        else
          ((C.mountain.row (q-b*C.rise)).parent s).map (fun p => p+b*C.coordinates.length)
      else ((C.mountain.row q).parent s).map (C.coordinates.parentCopy b) := by
  simp only [expandedMountain,dif_pos l]
  let C := lowerCtx h k l
  change C.parent q x = _
  unfold Context.parent
  rw [if_neg (Nat.not_le.mpr (show C.coordinates.x < x from lt))]
  dsimp only
  rw [show C.coordinates.source x = s from src]
  simp only [show C.InCone s from c,true_and]
  rfl

end OneY.WeakTR
