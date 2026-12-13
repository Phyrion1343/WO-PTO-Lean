import OneYTruth.OmegaPTO.Final
import OneYTruth.OmegaPTO.Seven
import OneYTruth.OmegaPTO.FairSumFragments
import OneYTruth.OmegaPTO.FairSumMembership
import OneYTruth.OmegaPTO.TableChecks
import OneYTruth.OmegaPTO.PublicFields

/-!
# Exact WO ordinals of weak-magma ω-Y without extraction

The physical seeds are [1,D+2]. The key length K is D−1, and
theoryAt K is the external scheme of finite-band reflection sentences.
The first conjunct uses the WO sentence alone. The second also requires
proofs of totality and strict linearity for the given program.
-/
namespace OmegaY.PTO
open Expansion.Dynamics Ordinal OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

theorem seed_exact (D : Nat) (p : 0 < D) :
    b D = woPTO aca₀ (theoryAt (D-1)) ∧ b D = woPTO strongBase (theoryAt (D-1)) :=
  Final.fixed_seed seven D p

theorem descendants_exact (D : Nat) (p : 0 < D) :
    ∃ i : IsWellOrder _ (Subrel Before (fun s => Desc s.val (seed D))),
      @type _ _ i = woPTO aca₀ (theoryAt (D-1)) ∧
      @type _ _ i = woPTO strongBase (theoryAt (D-1)) :=
  Final.descendants seven D p

theorem omega_exact :
    omegaType = (⨆ K, woPTO aca₀ (theoryAt K)) ∧
    omegaType = woPTO aca₀ unionTheory :=
  ⟨Final.supremum seven,(Final.union seven).1.symm⟩

theorem omega_exact_strong :
    omegaType = (⨆ K, woPTO strongBase (theoryAt K)) ∧
    omegaType = woPTO strongBase unionTheory :=
  ⟨Final.strong_supremum seven,(Final.union seven).2.symm⟩

theorem rank_calibration : b 1 = seedRank 2 ∧ b 2 = type OneY.Numeric.GeneratedLt :=
  ⟨Final.bottom,Final.unary seven⟩

theorem seed_jump (D : Nat) (p : 0 < D) : epsilonAbove (b D) < b (D+1) :=
  Final.jump seven D p

theorem fixed_fair_lub (K : Nat) :
    IsLUB (Set.range (fun r => type (Fair.Lt K r))) (b (K+1)) := Final.fair_lub seven K

theorem fixed_fair_lt (K r : Nat) : type (Fair.Lt K r) < b (K+1) := Final.fair_lt seven K r

theorem primitive_presentation (K : Nat) :
    NoSearch (Fair.Sum.presentation K).index ∧ (Fair.Sum.presentation K).otp = b (K+1) :=
  ⟨Fair.Sum.primitive K,(Fair.Sum.pto K).1.symm.trans (Final.fixed seven K).1⟩

theorem scheme_audit (K n : Nat) (ρ : Nat → Nat) (η : Nat → Nat → Prop) :
    (Sentence.scheme K n).Real standard (fun _ => True) ρ η ↔ HasBands K (n+1) :=
  Sentence.reflection_full ρ η K n

end OmegaY.PTO

#print axioms OmegaY.PTO.seven
#print axioms OmegaY.PTO.seed_exact
#print axioms OmegaY.PTO.descendants_exact
#print axioms OmegaY.PTO.omega_exact
#print axioms OmegaY.PTO.omega_exact_strong
#print axioms OmegaY.PTO.rank_calibration
#print axioms OmegaY.PTO.seed_jump
#print axioms OmegaY.PTO.fixed_fair_lub
#print axioms OmegaY.PTO.fixed_fair_lt
#print axioms OmegaY.PTO.primitive_presentation
#print axioms OmegaY.PTO.scheme_audit
#print axioms OmegaY.PTO.Sentence.theory_membership
#print axioms OmegaY.PTO.Sentence.union_membership

