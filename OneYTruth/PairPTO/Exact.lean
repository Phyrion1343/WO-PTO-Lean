import OneYTruth.PairPTO.GeometricCode
import OneYTruth.PairPTO.Cofinal
import OneY.PairPTO.NativeRound

/-!
# Exact geometric comparison

All parameters of the intermediate paid-block simulation are discharged
here. The ordinal on the right is the position of the actual seed (1,s+2).
-/
namespace OneY.PairPTO
open Native Ordinal
open scoped Ordinal

theorem native_pays (s : Nat) : Pays s := by
  intro x c k j t D rd len b root hk N
  exact paid_round rd len b root hk N

theorem rounds_lub {s : Nat} (hs : 0 < s) :
    IsLUB (Set.range (roundRank hs)) (seedRank (s+1)) :=
  rank_cofinal (native_pays s) hs

theorem beta_eq {s : Nat} (hs : 0 < s) : beta s hs = seedRank (s+1) :=
  (beta_lub hs).unique (rounds_lub hs)

theorem seed_fixed {s : Nat} (hs : 0 < s) : ω ^ seedRank (s+1) = seedRank (s+1) := by
  rw [← beta_eq hs]
  exact beta_fixed hs

theorem geom_exact {s : Nat} (hs : 0 < s) :
    letI := geomOrder hs
    Ordinal.type (geomComparator s) = seedRank (s+1) := by
  letI := geomOrder hs
  exact (geom_type hs).trans (beta_eq hs)

theorem geom_lub : IsLUB (Set.range fun n => beta (n+1) (Nat.zero_lt_succ n)) alpha := by
  simp_rw [beta_eq]
  exact alpha_lub 2

end OneY.PairPTO
#print axioms OneY.PairPTO.rounds_lub
#print axioms OneY.PairPTO.seed_fixed
#print axioms OneY.PairPTO.geom_exact
#print axioms OneY.PairPTO.geom_lub
