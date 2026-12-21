import OneYTruth.WeakTR.LiftTranslate

/-! Every observed parent after a matched ordinary expansion has the required translated row. At a seam the lower rows are read from the old terminal. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace LiftTail
variable (d : LiftTail s u a b H)
include d

theorem cold_parent (h : Hit s 0 k c)
    (q : Hit u 0 (levelAt s u b H c k) (c+b)) (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) (i : ℕ) :
    localRef (a+b) (par (expand u N) (levelAt s u b H y i) (column q j (y+b))) =
      localRef a (par (expand s N) i (column h j y)) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := d.end_eq e
  have z : y+b < last u := by omega
  have eq₀ := d.relocate h q l j i v (w.trans e)
  by_cases m : y = c
  · subst y
    rcases le_or_gt k i with k'|k'
    · have e₁ : par (expand s N) i (column h j c) = (par s i c).map (column h j) :=
        (column_rows h r w 0 i (fun _ => k')).2
      have e₂ : par (expand u N) (levelAt s u b H c i) (column q j (c+b)) = (par u (levelAt s u b H c i) (c+b)).map (column q j) :=
        (column_rows q r z 0 _ (fun _ => (level_lt s u b H c).monotone k')).2
      rw [e₁,e₂]
      exact eq₀
    cases j with
    | zero =>
      rw [Cold.col_zero,Cold.col_zero,
        ← show par s i c = par (expand s N) i c from ((frozen _ _).rows i).2 _ w,
        ← show par u (levelAt s u b H c i) (c+b) = par (expand u N) (levelAt s u b H c i) (c+b) from ((frozen _ _).rows (levelAt s u b H c i)).2 _ z]
      exact d.parent c l (w.trans e) i
    | succ j =>
      rw [Cold.seam_eq h r k',Cold.seam_eq q r (level_lt s u b H c k'),t,
        d.owner l e (show anc s k c (last s) from .direct h.1) k'.le]
      exact d.relocate h q l j i (v.trans w.le) e
  rw [Cold.leg h r w (.inl m) i,Cold.leg q r z (.inl (by omega)) (levelAt s u b H y i)]
  exact eq₀

#print axioms cold_parent
end LiftTail

end Seed

end OneY.WeakTR
