import OneYTruth.OmegaPTO.Fixed
import OneYTruth.OmegaPTO.FormulaLower

/-! Exact WO ordinals for the actual two-sorted reflection schemes.
No lower-bound hypothesis about internal provability remains here. -/
namespace OmegaY.PTO
open OneY.PairPTO.Calibration Ordinal OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

theorem reflection_exact (K : Nat) :
    woPTO aca₀ (theoryAt K) = scale K ∧ woPTO strongBase (theoryAt K) = scale K :=
  fixed_calibration (Sentence.derivable K)

theorem reflection_zero :
    woPTO aca₀ (theoryAt 0) = seedRank 2 :=
  (reflection_exact 0).1.trans Zero.exact_scale

theorem reflection_one :
    woPTO aca₀ (theoryAt 1) = type OneY.Numeric.GeneratedLt :=
  (reflection_exact 1).1.trans Unary.unary_scale

theorem reflection_jump (K : Nat) :
    epsilonAbove (woPTO aca₀ (theoryAt K)) < woPTO aca₀ (theoryAt (K+1)) := by
  rw [(reflection_exact K).1,(reflection_exact (K+1)).1]
  exact scale_jump K

theorem reflection_union :
    woPTO aca₀ unionTheory = allScales ∧ woPTO strongBase unionTheory = allScales :=
  union_of_lower Sentence.derivable

theorem fixed_bound (K : Nat) : b (K+1) ≤ woPTO aca₀ (theoryAt K) :=
  (b_le_scale K).trans_eq (reflection_exact K).1.symm

theorem union_bound : omegaType ≤ woPTO aca₀ unionTheory :=
  omegaType_le_scales.trans_eq reflection_union.1.symm

theorem fixed_exact_of_seven (K : Nat) (s : ∀ r, Seven K (2*(r+1)+1)) :
    woPTO aca₀ (theoryAt K) = b (K+1) ∧ woPTO strongBase (theoryAt K) = b (K+1) :=
  exact_seed_of_seven (Sentence.derivable K) s

/-- Only positive key lengths are needed to calibrate the union. -/
theorem union_exact_of_seven (s : ∀ k r, Seven (k+1) (2*(r+1)+1)) :
    woPTO aca₀ unionTheory = omegaType ∧ woPTO strongBase unionTheory = omegaType := by
  have h : allScales ≤ omegaType := by
    refine Ordinal.iSup_le_iff.mpr fun k => ?_
    have l : scale k < scale (k+1) := (epsilonAbove_lt _).trans (scale_jump k)
    rw [Fair.scale_eq_of_seven _ (s k)] at l
    exact (l.trans (rho_lt _)).le
  rw [← le_antisymm h omegaType_le_scales]
  exact reflection_union

end OmegaY.PTO
#print axioms OmegaY.PTO.reflection_exact
#print axioms OmegaY.PTO.reflection_zero
#print axioms OmegaY.PTO.reflection_one
#print axioms OmegaY.PTO.reflection_jump
#print axioms OmegaY.PTO.reflection_union
#print axioms OmegaY.PTO.fixed_bound
#print axioms OmegaY.PTO.union_bound
#print axioms OmegaY.PTO.union_exact_of_seven
