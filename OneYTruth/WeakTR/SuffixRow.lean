import OneYTruth.WeakTR.SuffixCone

/-! Read every copied contour or filling leg at its unique source row. This also covers the old terminal at a seam. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def sourceRow (H j i : ℕ) := if i < H then i else max H (i-j)

theorem Hot.reference_row (h : Hot s c H p) (l : j ≤ N) (d : c < y)
    (v : y ≤ last s) (t : y = last s → j < N) (w : h.ctx.InCone y) (i : ℕ) :
    par (expand s N) i (h.atCol j y) =
      (par s (sourceRow H j i) y).map (h.atCol j) := by
  have τ (r : ℕ) (e : H ≤ r) :
      ((h.ctx.mountain.row r).parent y).map (fun z => z+j*h.ctx.coordinates.length) =
        (par s r y).map (h.atCol j) := by
    change (par s r y).map _ = _
    cases m : par s r y with
    | none => rfl
    | some z =>
      have a := (h.same_cone (show anc s r z y from .direct m) e).mpr w
      exact congrArg some (h.shift j (h.ctx.root_le_of_inCone a)).symm
  rw [h.parent l d v t]
  unfold sourceRow
  rcases lt_or_ge i H with q|q
  · rw [if_pos q,h.ctx.parent_encode_low d v (h.floor.symm ▸ q : i < h.ctx.floor) j]
    rfl
  rw [if_neg q.not_gt]
  by_cases g : i ≤ H+j
  · rw [max_eq_left (by omega : i-j ≤ H),h.ctx.parent_encode_reference d v w j
      (by rw [h.floor]; exact q) (by rw [h.floor,h.rise,Nat.mul_one]; exact g)]
    exact (τ _ h.floor.ge).trans (by rw [h.floor])
  have t₀ : i = (i-j)+j*h.ctx.rise := by rw [h.rise,Nat.mul_one]; omega
  rw [max_eq_right (by omega : H ≤ i-j)]
  conv => lhs; rw [t₀,h.ctx.parent_encode_lifted d v w (by rw [h.floor]; omega) j]
  exact τ (i-j) (by omega)

#print axioms Hot.reference_row

end Seed

end OneY.WeakTR
