import OneYTruth.WeakTR.LocalProfile

/-! Any later cut crossing a completed subtree starts no later than its root. A surviving first or second chip has a genuine earlier witness. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem EndBelow.cannot_cut (p : EndBelow s x n) (v : n ≤ last s)
    (k : anc s 0 c (last s)) (b : c < n) : c < x := by
  have w : last s < s.values.length := by
    have := k.lt
    unfold last at *
    omega
  exact lt_of_not_ge (fun l => p.sealed l b v w k)

theorem EndBelow.apart (p : EndBelow s x n) (v : n ≤ last s)
    (k : anc s 0 c (last s)) : c < x ∨ n ≤ c := by
  rcases lt_or_ge c n with r|r
  · exact .inl (p.cannot_cut v k r)
  exact .inr r

theorem Second.frozen_at (q : Second s a x c) (f : Front s a x)
    (e : Second s a x y) (l : y < c) (p : EndBelow s y n)
    : n ≤ c := by
  by_contra! j
  exact f.1.no_three e.1 q.1 (.direct e.2) (p.2.2.1 _ l j)

theorem Second.earlier_fixed (h : Hit s 0 0 c) (q : Second s a x c)
    (f : Front s a x) (e : Second s a x y) (l : y < c) (p : EndBelow s y n) (N : ℕ) :
    EndBelow (expand s N) y n ∧ shapeList (expand s N) y n = shapeList s y n := by
  have j := cut_left h
  have t := q.frozen_at f e l p
  exact p.cut (t.trans_lt j) (by rw [h.width];unfold last;omega)

#print axioms Second.earlier_fixed

end Seed

end OneY.WeakTR
