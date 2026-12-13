import OneYTruth.ACA.Strong
import OneYTruth.ACA.UniformPR
import OneYTruth.ACA.PairStandard
import OneYTruth.ACA.RawAtoms
import OneYTruth.ACA.Target

/-!
# The two external schemes for 1-Y

Each index n selects the positive layer number n + 1. The two-sorted
presentation uses program relations, arithmetic comprehension with
parameters, and number induction. The extra axioms are individual
closed sentences. No truth predicate is part of the final base.
-/
namespace OneY.PairPTO.ACA.Second
open Calibration Ordinal

def pairAxioms : Set Formula := Set.range uniformF
def geometricAxioms : Set Formula := Set.range uniformG

/-- The two WO proof-theoretic ordinals, with program indices retained. -/
theorem oneY_pto :
    woPTO aca₀ pairAxioms = type OneY.Numeric.GeneratedLt ∧
    woPTO aca₀ geometricAxioms = type OneY.Numeric.GeneratedLt :=
  ⟨uniform_pair,uniform_geom⟩

/-- Every single provably well-ordered presentation lies strictly below
the supremum. This is uniform in the choice of the two theories. -/
theorem strict_below {T : Presentation}
    (p : Proven aca₀ pairAxioms T ∨ Proven aca₀ geometricAxioms T) :
    T.otp < type OneY.Numeric.GeneratedLt := by
  rcases p with p|p
  · have v : Realized uniformF pair :=
      fun m n h => (uniformF_eq m.sound _ n).mpr (pair_realized m n h)
    obtain ⟨i,u⟩ := proof_bound pa_correct v T p
    exact u.trans_lt (pair_strict i)
  · have v : Realized uniformG geom :=
      fun m n h => (uniformG_eq m.sound _ n).mpr (geom_realized m n h)
    obtain ⟨i,u⟩ := proof_bound pa_correct v T p
    exact u.trans_lt (geom_epsilon_lt i)

theorem strong_exact {H J : Nat → Formula} {C : Nat → Presentation}
    (e : Equivalent H J) (u : Realized J C)
    (cof : IsLUB (Set.range fun n => (C n).otp) alpha)
    (bound : ∀ n, epsilonAbove (C n).otp ≤ alpha)
    (ns : ∀ n, NoSearch (C n).index)
    (proof : ∀ n, Proven arithmeticTruth (Set.range J) (C n)) :
    woPTO strongBase (Set.range H) = type OneY.Numeric.GeneratedLt := by
  have v : Realized H C := fun m n h => (e m.sound _ n).mpr (u m n h)
  have ub := strong_upper H (scheme_bound pa_correct v bound)
  have lower (n : Nat) : ∃ T, NoSearch T.index ∧ Proven strongBase (Set.range H) T ∧
      (C n).otp ≤ T.otp := by
    apply strong_cofinal (ns n)
    apply complete
    intro N i W D non base hyp
    let m : ModelOf numberTruth W D := ⟨non,base⟩
    apply sound (proof n) base
    rintro _ ⟨k,rfl⟩
    exact (e (m.transfer (fun _ => False)) D k).mp (hyp _ ⟨k,rfl⟩)
  have lub : IsLUB (spectrum strongBase (Set.range H)) alpha := by
    refine ⟨ub,fun a h => cof.2 ?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨T,_,d,b⟩ := lower n
    exact b.trans (h ⟨T,d,rfl⟩)
  obtain ⟨T,_,d,_⟩ := lower 0
  exact lub.csSup_eq ⟨_,T,d,rfl⟩

/-- The same ordinals when the theory must also prove that the comparison
program is total with Boolean output and defines a strict total order. -/
theorem oneY_strong_pto :
    woPTO strongBase pairAxioms = type OneY.Numeric.GeneratedLt ∧
    woPTO strongBase geometricAxioms = type OneY.Numeric.GeneratedLt := by
  constructor
  · apply strong_exact uniformF_eq pair_realized pair_cofinal pair_epsilon_le _ reflection_lower
    intro n
    unfold pair
    apply Presentation.family_noSearch
  · apply strong_exact uniformG_eq geom_realized geom_cofinal
      (fun n => (geom_epsilon_lt n).le) _ geometric_lower
    intro n
    unfold geom
    apply Presentation.family_noSearch

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.oneY_pto
#print axioms OneY.PairPTO.ACA.Second.strict_below
#print axioms OneY.PairPTO.ACA.Second.oneY_strong_pto
