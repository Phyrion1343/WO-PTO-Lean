import OneYTruth.WeakTR.ShorterTree

/-! The suffix after one additional copy is exactly the localized suffix for the preceding choice, with all parent rows. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Cold
variable (h : Hit s 0 k c)
include h

theorem short_list (N : ℕ) :
    shapeList (expand s (N+1)) (last s) (expand s (N+1)).values.length =
      shapeList (expand s N) c (expand s N).values.length := by
  have e := cut_left h
  have v := (finish_lt h N).trans_eq (finish_eq h N)
  rw [move h le_rfl] at v
  have l : (expand s (N+1)).values.length - last s =
      (expand s N).values.length - c := by rw [short_width h];omega
  rw [shapeList,shapeList,l]
  refine List.map_congr_left ?_
  intro i m
  have b := List.mem_range.mp m
  have p := short_sign h (show c ≤ c+i by omega)
    (show c+i < (expand s N).values.length by omega)
  rwa [show c+i+(last s-c) = last s+i by omega] at p

#print axioms short_list
end Cold

end Seed

end OneY.WeakTR
