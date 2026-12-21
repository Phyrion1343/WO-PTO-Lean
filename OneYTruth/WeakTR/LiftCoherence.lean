import OneYTruth.WeakTR.LiftMarks

/-! At each seam below the paid row, the old parent of the terminal and the paying column lie on the same old ancestry chain. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

theorem cold_mark_edge (h : Hit s 0 k c) (q : Hit u 0 r (c+b)) (l : a ≤ c)
    (v : a ≤ y) (w : y < last s) (t : j ≤ N)
    (z : a ≤ x) (p : par (expand s N) H (column h j y) = some x) :
    marked (expand s N) (expand u N) b x ↔ marked s u b y := by
  have e : last s < s.values.length := by unfold last at *;omega
  have reg (p : (par s H y).map (column h j) = some x) :
      marked (expand s N) (expand u N) b x ↔ marked s u b y := by
    obtain ⟨i,f,rfl⟩ := Option.map_eq_some_iff.mp p
    have a₀ := (col_bound h l _ _).mp z
    have t₀ : anc s H i y := .direct f
    exact (d.cold_mark h q l a₀ (t₀.lt.trans w) t).trans (d.uniform _ _ a₀ (w.trans e) t₀)
  by_cases m : y = c
  case neg => exact reg ((Cold.leg h t w (.inl m) H).symm.trans p)
  subst y
  rcases le_or_gt k H with g|g
  · exact reg ((column_rows h t w 0 H (fun _ => g)).2.symm.trans p)
  cases j with
  | zero =>
    rw [Cold.col_zero] at p
    apply reg
    rw [show column h 0 = id from funext (Cold.col_zero h),Option.map_id]
    exact (((frozen _ _).rows H).2 _ w).trans p
  | succ j =>
    rw [Cold.seam_eq h t g] at p
    obtain ⟨i,f,rfl⟩ := Option.map_eq_some_iff.mp p
    have a₀ := (col_bound h l _ _).mp z
    have t₀ : anc s H i (last s) := .direct f
    have t₁ := down (show anc s k c (last s) from .direct h.1) g.le
    exact (d.cold_mark h q l a₀ t₀.lt (Nat.le_of_succ_le t)).trans
      ((d.uniform _ _ a₀ e t₀).trans (d.uniform _ _ l e t₁).symm)

#print axioms cold_mark_edge
end Paired

end Seed

end OneY.WeakTR
