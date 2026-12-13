import OneYTruth.ACA.Upper
import OneYTruth.ACA.GeometricFormula
import OneYTruth.ACA.PairFormula

/-! Upper bounds for the original sentences. Only first-order truth,
number induction and arithmetic comprehension are needed to build
the separating model. There is no proof-theoretic calibration input. -/
namespace OneY.PairPTO.ACA.Second
open Calibration Ordinal
open scoped Ordinal

noncomputable def F (n : Nat) := reflection (n+1)
noncomputable def G (n : Nat) := geometric (n+1)

theorem pair_realized : Realized F pair := by
  intro b j M n h
  letI := M.inhabited
  exact reflection_of_ti M.sound n (M.small _ (presented_ranked _ h))

theorem geom_realized : Realized G geom := by
  intro b j M n h
  letI := M.inhabited
  exact (geometric_iff M.sound (M.small _ (natural_ranked ((omega_otp _).trans h))) n).mpr
    (M.small _ (presented_ranked _ h))

theorem pair_strict (n : Nat) : epsilonAbove (pair n).otp < alpha := by
  rw [pair_type]
  refine (fragment_separation _).trans ?_
  exact (kappa_bounds _).2.trans (rho_lt_alpha _)

variable {B : Set Formula}
theorem strict_provable (h : Correct B) {T : Presentation}
    (p : Proven (theory B) (Set.range F) T ∨ Proven (theory B) (Set.range G) T) :
    T.otp < alpha := by
  rcases p with p | p
  · obtain ⟨i,u⟩ := proof_bound h pair_realized T p
    exact u.trans_lt (pair_strict i)
  · obtain ⟨i,u⟩ := proof_bound h geom_realized T p
    exact u.trans_lt (geom_epsilon_lt i)

theorem both_upper (h : Correct B) :
    alpha ∈ upperBounds (spectrum (theory B) (Set.range F)) ∧
    alpha ∈ upperBounds (spectrum (theory B) (Set.range G)) :=
  ⟨scheme_bound h pair_realized pair_epsilon_le,
    scheme_bound h geom_realized fun n => (geom_epsilon_lt n).le⟩

theorem upper_truth :
    alpha ∈ upperBounds (spectrum arithmeticTruth (Set.range F)) ∧
    alpha ∈ upperBounds (spectrum arithmeticTruth (Set.range G)) :=
  both_upper truth_correct

/-- For either original scheme it now suffices to exhibit cofinal proven
orders. They need not be the canonical comparison programs. -/
theorem exact_of_lower {H : Nat → Formula} {C : Nat → Presentation}
    (ub : alpha ∈ upperBounds (spectrum (theory B) (Set.range H)))
    (cof : IsLUB (Set.range fun n => (C n).otp) alpha)
    (l : ∀ n, ∃ T, Proven (theory B) (Set.range H) T ∧ (C n).otp ≤ T.otp) :
    woPTO (theory B) (Set.range H) = type OneY.Numeric.GeneratedLt := by
  have lub : IsLUB (spectrum (theory B) (Set.range H)) alpha := by
    refine ⟨ub,fun a h => cof.2 ?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨T,d,u⟩ := l n
    exact u.trans (h ⟨T,d,rfl⟩)
  obtain ⟨T,d,_⟩ := l 0
  exact lub.csSup_eq ⟨_,T,d,rfl⟩

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.strict_provable
#print axioms OneY.PairPTO.ACA.Second.upper_truth
