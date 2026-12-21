import OneYTruth.WeakTR.SplitBounds

/-! Endpoint characterization in terms of a guarded interval, and the strict move on a split child. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def BelowSize (s : ZeroY.Expr) (x v : ℕ) := EndBelow s x (x + v + 1)

theorem EndBelow.size (e : EndBelow s x n) : BelowSize s x (n - x - 1) := by
  unfold BelowSize
  have := e.1
  rwa [show x + (n-x-1)+1 = n by omega]

theorem EndBelow.complete (e : EndBelow s x n) (l : x < last s)
    (h : anc s 0 x (last s)) : n = s.values.length := by
  have r : last s < s.values.length := by unfold last at *;omega
  have a := e.2.1
  have z := not_le.mp (fun v => e.2.2.2 (last s) v r h)
  unfold last at *
  omega

theorem Second.interval_size (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (l : b ≤ N) :
    BelowSize s c (last s - c) ∧
    BelowSize (expand s N) (column h b c) (last s-c-1) := by
  have v := cut_left h
  have m := Second.end_old h
  have j := q.end_new h t l
  have eq : column h b (last s) - column h b c = last s - c := by
    rw [Cold.move h v.le,Cold.move h le_rfl];omega
  exact ⟨by unfold last; convert m.size using 1; omega, by rw [← eq]; exact j.size⟩

#print axioms Second.interval_size

end Seed

end OneY.WeakTR
