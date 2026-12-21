import OneYTruth.WeakTR.Lineage

/-! Equality of the whole copied profile with the old profile minus its last entry, uniformly over all copies. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem CropMap.list (d : CropMap s u a n x m f) (ax : a ≤ x) :
    shapeList u x m = (shapeList s a n).take (m-x) := by
  have h := d.2.2.1
  unfold shapeList
  rw [← List.map_take,List.take_range,min_eq_left (by omega : m-x ≤ n-a)]
  apply List.map_congr_left
  intro i t
  have e := List.mem_range.mp t
  have b : a+i+1 < n := by omega
  have q := (d.2.2.2.1 (a+i) (by omega) b).1
  rw [Nat.add_sub_cancel_left] at q
  rw [← q]
  exact d.sign ax (by omega) b

theorem Second.lineage (h : Hit s 0 0 c) (q : Second s a x c) (t : Front s a x)
    (l : b ≤ N) :
    shapeList (expand s N) (column h b c) (column h b (last s)) =
      (shapeList s c s.values.length).take (last s-c) ∧
    (shapeList (expand s N) (column h b c) (column h b (last s))).length + 1 =
      (shapeList s c s.values.length).length := by
  have m : c ≤ column h b c := by rw [Cold.move h le_rfl];omega
  have w := q.shorter h t l
  have j := cut_left h
  have d : column h b (last s) - column h b c = last s-c := by
    rw [Cold.move h j.le,Cold.move h le_rfl];omega
  constructor
  · rw [w.list m,d]
  simp only [shapeList,List.length_map,List.length_range]
  exact w.2.2.1

#print axioms Second.lineage

end Seed

end OneY.WeakTR
