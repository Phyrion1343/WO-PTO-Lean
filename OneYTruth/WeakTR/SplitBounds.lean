import OneYTruth.WeakTR.SplitShorter

/-! A later column cannot read any point of a finished bottom subtree, even at a higher row. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem EndBelow.sealed (p : EndBelow s x n)
    (l : x ≤ y) (r : y < n) (e : n ≤ z) (v : z < s.values.length) :
    ¬anc s i y z := by
  intro g
  have a := down g (Nat.zero_le _)
  apply p.2.2.2 z e v
  rcases l.eq_or_lt with rfl|t
  · exact a
  exact (p.2.2.1 y t r).trans a

theorem EndBelow.zero (p : EndBelow s x n)
    (l : x < y) (r : y < n) (g : par s 0 y = some z) : x ≤ z := by
  have a := p.2.2.1 y l r
  exact le_of_not_gt (fun h => no_through g h a)

theorem Second.disjoint (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (l : b ≤ N)
    (r : b < i) (w : c ≤ y) (e : column h i y < (expand s N).values.length)
    (u : c ≤ z) (g : z < last s) :
    ¬anc (expand s N) j (column h b z) (column h i y) := by
  refine (q.end_new h t l).sealed ((Cold.mono h b).monotone u) (Cold.mono h b g) ?_ e
  rw [← Cold.next h b]
  unfold column
  rw [(cut h).parentCopy_bad _ (le_refl c),(cut h).parentCopy_bad _ w]
  exact Nat.add_le_add w (Nat.mul_le_mul_right _ r)

#print axioms Second.disjoint

end Seed

end OneY.WeakTR
