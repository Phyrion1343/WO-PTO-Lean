import OneYTruth.PairPTO.Continuation
import OneYTruth.PairPTO.GeomCalibration
import OneYTruth.PairPTO.GeomRuns
import OneYTruth.PairPTO.PairIdeal
import OneYTruth.PairPTO.IndexSemantics

/-!
# The two 1-Y comparisons

The ordinal identities in the first section are unconditional. The second
section uses arithmetically closed collections of reals on standard ℕ.
The last section concerns derivability. Its hypotheses are explicit.
-/
namespace OneY.PairPTO
open Ordinal
open scoped Ordinal

/-! ## External ordinals of the two recursive presentations -/

theorem pair_exact :
    (⨆ n : Nat, Ordinal.type (Sparse.Code.lt (n+1))) = alpha := by
  simp_rw [code_type]
  exact kappa_lub.ciSup_eq

theorem pair_closed_exact :
    (⨆ n : Nat, epsilonAbove (Ordinal.type (Sparse.Code.lt (n+1)))) = alpha :=
  code_lub.ciSup_eq

theorem geometric_exact :
    (⨆ n : Nat, (Calibration.geom n).otp) = alpha :=
  Calibration.geom_cofinal.ciSup_eq

theorem geometric_closed_exact :
    (⨆ n : Nat, epsilonAbove (Calibration.geom n).otp) = alpha :=
  Calibration.geom_epsilon_lub.ciSup_eq

/-- The uniform strict reverse bound and the continuation bound in paper
notation, with r=n+1 and d_m=seedRank (m-1). -/
theorem comparison (n N : Nat) :
    seedRank (n+1) ≤ Ordinal.type (Sparse.Code.lt (n+1)) ∧
    Ordinal.type (Sparse.Code.lt (n+1)) < seedRank (n+4) ∧
    Q.q n N < seedRank (n+4) := by
  rw [code_type]
  exact ⟨(kappa_bounds _).1,(kappa_bounds _).2,Q.q_bound n N⟩

/-- Both suprema are the lexicographic order type of actual generated words. -/
theorem same_ordinal :
    (⨆ n, (Calibration.pair n).otp) = Ordinal.type OneY.Numeric.GeneratedLt ∧
    (⨆ n, (Calibration.geom n).otp) = Ordinal.type OneY.Numeric.GeneratedLt :=
  ⟨Calibration.pair_cofinal.ciSup_eq,geometric_exact⟩

/-! ## Relative descent on standard natural numbers -/

namespace Ideal

def GeometricSentence (M : Ideal) (s : Nat) : Prop :=
  ¬ ∃ n, ∃ g : Nat → Scripts.Box, M.Fun g ∧ g 0 = Scripts.pack s (start n) ∧
    ∀ j, ∃ i, Scripts.finishB s i (some (g j)) = some (g (j+1))

theorem interpretations (M : Ideal) (n : Nat) :
    (M.PairSentence (n+1) ↔ M.WO (Calibration.pair n).lt) ∧
    (M.GeometricSentence (n+1) ↔ M.WO (Calibration.geom n).lt) :=
  ⟨M.pair_iff (Nat.zero_lt_succ n),(M.geom_runs_iff (n+1)).symm⟩

/-- The same equivalences for the program indices mentioned by the
syntactic reduction. ProgramLt uses a number quantifier over run times. -/
theorem indexed (M : Ideal) (n : Nat) :
    (M.PairSentence (n+1) ↔ M.WO (ProgramLt (Calibration.pair n).index)) ∧
    (M.GeometricSentence (n+1) ↔ M.WO (ProgramLt (Calibration.geom n).index)) := by
  rw [program_eq,program_eq]
  exact M.interpretations n

theorem down (M : Ideal) (n : Nat) :
    (M.PairSentence (n+2) → M.PairSentence (n+1)) ∧
    (M.GeometricSentence (n+2) → M.GeometricSentence (n+1)) := by
  refine ⟨pair_down (Nat.zero_lt_succ n) (Nat.le_succ _),fun h => ?_⟩
  exact (M.geom_runs_iff (n+1)).mp
    (geom_down (Nat.le_succ _) ((M.geom_runs_iff (n+2)).mpr h))

end Ideal

/-! ## Syntactic consequences given the single-WO bounds and the bridges -/

namespace Calibration
variable {S : Type}

theorem primitive_programs (n : Nat) :
    NoSearch (pair n).index ∧ NoSearch (geom n).index :=
  ⟨Presentation.family_noSearch (fun j => Sparse.Code.lt (j+1)) Sparse.Code.uniform_lt codeOrder n,
    Presentation.family_noSearch (fun j => geomComparator (j+1)) geom_uniform
      (fun j => geomOrder (Nat.zero_lt_succ j)) n⟩

/-- Supremum of the types of computable well-orders proved in the
specified finitary calculus. The theorems also give IsLUB directly. -/
noncomputable def woPTO (K : Calculus S) (Γ : Set S) : Ordinal.{0} :=
  sSup (spectrum K Γ)

theorem pair_pto (K : Calculus S) (F : Nat → S)
    (h : Bridge K F pair) (one : upper K pair) :
    woPTO K (Set.range F) = Ordinal.type OneY.Numeric.GeneratedLt :=
  (pair_calibrate_upper K F h one).csSup_eq ⟨_,h.otp_mem 0⟩

theorem geom_pto (K : Calculus S) (G : Nat → S)
    (h : Bridge K G geom) (one : upper K geom) :
    woPTO K (Set.range G) = Ordinal.type OneY.Numeric.GeneratedLt :=
  (geom_calibrate_upper K G h one).csSup_eq ⟨_,h.otp_mem 0⟩

theorem fragment_pto (K : Calculus S) (G : Nat → S)
    (h : Bridge K G geom) (one : single K geom) (n : Nat) :
    woPTO K {G n} = epsilonAbove (seedRank (n+2)) :=
  (geom_fragment K G n (h.forward n) (h.backward n) (one n)).csSup_eq
    ⟨_,geom n,h.forward n,rfl⟩

end Calibration
end OneY.PairPTO

#print axioms OneY.PairPTO.Sparse.Least.witness_iff
#print axioms OneY.PairPTO.comparison
#print axioms OneY.PairPTO.pair_exact
#print axioms OneY.PairPTO.pair_closed_exact
#print axioms OneY.PairPTO.geometric_closed_exact
#print axioms OneY.PairPTO.same_ordinal
#print axioms OneY.PairPTO.Ideal.interpretations
#print axioms OneY.PairPTO.Ideal.indexed
#print axioms OneY.PairPTO.Calibration.primitive_programs
#print axioms OneY.PairPTO.Ideal.down
#print axioms OneY.PairPTO.Calibration.pair_pto
#print axioms OneY.PairPTO.Calibration.geom_pto
#print axioms OneY.PairPTO.Calibration.fragment_pto
