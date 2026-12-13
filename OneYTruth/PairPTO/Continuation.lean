import OneYTruth.PairPTO.Canonical
import OneY.PairPTO.Continuation
import OneY.PairPTO.QSeed
import Mathlib.SetTheory.Ordinal.Rank

/-! Uniform bound for the continuation game, including arbitrary side histories.
Here r denotes the zero-based top layer. -/
namespace OneY.PairPTO.Q
open Ordinal

def opening (r N : Nat) : Board (r+1) :=
  ⟨N+3, seed r N, seed_bound, N, by omega⟩

theorem open_mark (r N : Nat) :
    ∃ x, AtMark (Sparse.pair (r+1)) (opening r N) x ∧ Sparse.lt x (Sparse.left (r+1)) := by
  obtain ⟨f,h,lt⟩ := seed_maps (Sparse.pair (r+1)) Sparse.lt_trans N
  exact ⟨f N,⟨f,h,rfl⟩,lt⟩

theorem opening_acc (r N : Nat) : Acc Turn (opening r N) := by
  obtain ⟨_,h,_⟩ := open_mark r N
  exact accessible (Sparse.pair (r+1)) Sparse.lt_trans (sparseOrder (r+1)).wf h

noncomputable def q (r N : Nat) : Ordinal.{0} := (opening_acc r N).rank

theorem rank_le {r : Nat} {S : Board r} {x : Sparse.Point r}
    (a : Acc Turn S) (h : AtMark (Sparse.pair r) S x) :
    a.rank ≤ typein Sparse.lt x := by
  induction a generalizing x with
  | intro S _ ih =>
    rw [Acc.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨T,t⟩
    obtain ⟨y,lt,hy⟩ := turn_down (Sparse.pair r) Sparse.lt_trans h t
    exact Order.succ_le_iff.mpr (lt_of_le_of_lt (ih T t hy)
      ((Ordinal.typein_lt_typein Sparse.lt).mpr lt))

theorem q_lt_left (r N : Nat) :
    q r N < typein Sparse.lt (Sparse.left (r+1)) := by
  obtain ⟨_,h,lt⟩ := open_mark r N
  exact lt_of_le_of_lt (rank_le (opening_acc r N) h)
    ((Ordinal.typein_lt_typein Sparse.lt).mpr lt)

/-- q_{r+1,N} < d_{r+5}. The argument also allows N = 0. -/
theorem q_bound (r N : Nat) : q r N < seedRank (r+4) :=
  (q_lt_left r N).trans ((typein_lt_type _ _).trans (kappa_bounds (r+1)).2)

end OneY.PairPTO.Q
#print axioms OneY.PairPTO.Q.q_bound
