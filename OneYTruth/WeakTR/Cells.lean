import OneYTruth.WeakTR.Hits

/-! Reconstruct a selected cell by following the actual geometry, including raised rows. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

variable {s : ZeroY.Expr} {K d y k q x p : ℕ}

def cell (h : Hit s K d y) (k r x : ℕ) :=
  Reconstruction.value (expandedMountain (word s) h k)
    (if k = K then (badAtTerminalContext (word s) h).ordinaryContext.copyValue
      (topValue (layers (word s) K).row) else lowerTowerValues (word s) h (k+1)) r x

theorem cell_zero (h : Hit s K d y) (a : k ≤ K) (x : ℕ) :
    lowerTowerValues (word s) h k x = cell h k 0 x := by
  rcases a.eq_or_lt with rfl|t
  · rw [lowerTowerValues_active (word s) h]
    simp only [cell, if_true,expandedMountain,lt_self_iff_false,dif_neg,not_false_eq_true]
    rfl
  rw [lowerTowerValues_succ _ h t]
  simp only [cell,if_neg t.ne,expandedMountain,dif_pos t]

theorem cell_add (h : Hit s K d y) (k q x p : ℕ)
    (a : ((expandedMountain (word s) h k).row q).parent x = some p) :
    cell h k q x = cell h k (q+1) x + cell h k q p :=
  Reconstruction.value_recurrence _ _ a

theorem cell_top (h : Hit s K d y) (k q x : ℕ) (b : k < K)
    (a : (expandedMountain (word s) h k).height x = q) :
    cell h k q x = cell h (k+1) 0 x := by
  unfold cell
  rw [if_neg b.ne,← a,Reconstruction.value_top]
  exact cell_zero h b x

theorem cell_final (h : Hit s K d y) (q x : ℕ) (b : d ≤ q) :
    cell h K q x = (rows (layers (word s) K).row q).value
      ((badAtTerminalContext (word s) h).ordinaryContext.source0 x) := by
  simp only [cell,if_true,expandedMountain,lt_self_iff_false,dif_neg,not_false_eq_true]
  exact badAtTerminal_value_above _ h b _

theorem cell_seam (h : Hit s K d y) (a : k ≤ K) :
    cell h k 0 (s.values.length-1)+1 = (layers (word s) k).row.value (s.values.length-1) := by
  rw [← cell_zero h a]
  exact lowerTowerValues_first_seam_succ _ h _ a

theorem cell_old (h : Hit s K d y) (a : k ≤ K) (b : x < s.values.length-1) :
    cell h k 0 x = (layers (word s) k).row.value x := by
  rw [← cell_zero h a]
  exact (lowerTower_prefix_and_inputs _ h _ a).1 x b

theorem cell_original (h : Hit s K d y) (q x : ℕ) (b : x < s.values.length-1) :
    cell h K q x = (rows (layers (word s) K).row q).value x := by
  simp only [cell,if_true,expandedMountain,lt_self_iff_false,dif_neg,not_false_eq_true]
  let C := badAtTerminalContext (word s) h
  exact (C.value_original (topValue (layers (word s) K).row) b q).trans
    (Reconstruction.value_numeric_cell (layers (word s) K).row (layers (word s) K).positive q x)

end OneY.WeakTR
