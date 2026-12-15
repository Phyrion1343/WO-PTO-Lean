import OneYTruth.BareGap.Exact
import OneYTruth.BareGap.Challenge
import OneYTruth.BareGap.Descent

/-!
# The integer points of 1-Y

`minus n` and `plus n` are the local and global bare-cut theories.
The parameter `n` is the positive number of blocks. The point on the
right is the strict initial segment at the generated expression [1,n+2].
-/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO

theorem bare_cutoff {n : ℕ} (h : 0 < n) :
    (seedWord (n+1)).val.values = [1,n+2] ∧
    pto (minus n) = OneY.PairPTO.rho (seedWord (n+1)) ∧ pto (plus n) = OneY.PairPTO.rho (seedWord (n+1)) :=
  ⟨seed_values n,integer_points h⟩

theorem strict_growth {i j : ℕ} (h : 0 < i) (l : i < j) :
    pto (plus i) < pto (minus j) := by
  rw [(integer_points h).2,(integer_points (h.trans l)).1]
  exact seedRank_strict (Nat.succ_lt_succ l)

theorem two_blocks :
    pto (minus 2) = OneY.PairPTO.rho (seedWord 3) ∧ pto (plus 2) = OneY.PairPTO.rho (seedWord 3) :=
  integer_points (n:=2) (by decide)

#print axioms local_lower
#print axioms global_strict
#print axioms integer_points
#print axioms bare_cutoff
#print axioms strict_growth
#print axioms two_blocks
#print axioms finite_sup
end OmegaY.PTO.Gap.Thin.Bare
