import OneYTruth.WeakTR.FullUpper
import OneYTruth.WeakTR.PortLiteralComplete

/-!
# The WO ordinal of weak Π²₀-TR₀

Recursion runs over a real coding an order on a subset of the natural
numbers. Each stage returns a class of reals. The Boolean parameter
selects the additional global well-ordering axiom for the reals.
-/
namespace OneY.WeakTR
open PairPTO PairPTO.Calibration
open Source.Inner.Countable.Play.Ports.Segments.Forest.Packets.Actual

/-- Each proof uses a finite stage, allowed to depend on that proof. -/
theorem proof_below {b : Bool} {P : Presentation} (h : Source.proves b P) :
    ∃ m, P.otp < rho (term m) := by
  have d : Source.proves false P := by
    cases b
    · exact h
    exact Source.remove_order h
  apply (Source.below_iff P).mp
  apply Run.Value.perProof d
  intro H l
  exact Run.Value.removeBasic P (fun _ g =>
    Run.Value.registered (fun D => ⟨63,⟨Run.Value.service P D⟩⟩) g) l

/-- For each external m a provable recursive well-order goes beyond
the rank of the m-th genuine successor of the proposed point. -/
theorem cofinal_proofs (b : Bool) (m : ℕ) :
    ∃ P, Source.proves b P ∧ rho (term m) < P.otp := by
  obtain ⟨P,h,l⟩ := Source.lower_iff.mp lower_bound m
  refine ⟨P,?_,l⟩
  cases b
  · exact Source.remove_order h
  exact h

/-- The precise rank for each of the two displayed axiom sets. -/
theorem exact_pto (b : Bool) : Source.pto b = rho point := by
  cases b
  · exact Source.same_pto.symm.trans (le_antisymm full_upper lower_bound)
  exact le_antisymm full_upper lower_bound

theorem theta_exact :
    point.val.values = [1,3,4,2,5,8,10,4,9,14,17,10] ∧
    Source.pto true = rho point ∧ Source.pto false = rho point :=
  ⟨point_values,exact_pto true,exact_pto false⟩

#print axioms path
#print axioms point_rank
#print axioms Source.same_proofs
#print axioms full_upper
#print axioms all_stops
#print axioms lower_bound
#print axioms proof_below
#print axioms cofinal_proofs
#print axioms exact_pto
#print axioms theta_exact

end OneY.WeakTR
