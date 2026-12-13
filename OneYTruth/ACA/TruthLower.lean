import OneYTruth.ACA.Models
import OneYTruth.ACA.Join
import OneYTruth.ACA.GeoPairLower

/-! Lower bounds for the two schemes in the presence of true arithmetic.
The reflection-pair witness and an arbitrary induction predicate are
coded by one set before restricting the second-order domain. -/
namespace OneY.PairPTO.ACA.Second
open Calibration

theorem ModelOf.reflection_ti {N : Type} [Nonempty N] {W : Nat → N → N → Prop}
    {D : (N → Prop) → Prop} (m : ModelOf numberTruth W D) (n : Nat)
    (v : Valid W D (F n)) : Induct D (W (indexOf (pair n).index)) := by
  intro A ha
  let ρ := fun _ : Nat => Classical.arbitrary N
  obtain ⟨L,l,E,e,b,t⟩ := (real_reflection (fun _ => False) (n+1)).mp
    (v ρ (fun _ => A) (fun _ => ha))
  obtain ⟨P,p,dL,dE,dA⟩ := join (m.transfer (fun _ => False)) m.base l e ha
  have w : Induct (Definable W P) (PairSyntax.decode W L) :=
    fun _ a => t _ (m.closed p a)
  exact (m.transfer P).pair_lower (m.ti_with p) n dL dE ⟨ρ,b⟩ w A dA

theorem reflection_lower (n : Nat) : Proven arithmeticTruth (Set.range F) (pair n) := by
  apply complete
  intro N i W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  exact induction_valid (m.reflection_ti n (hyp _ ⟨n,rfl⟩))

theorem reflection_truth_pto :
    woPTO arithmeticTruth (Set.range F) = Ordinal.type OneY.Numeric.GeneratedLt :=
  exact_of_lower upper_truth.1 pair_cofinal fun n => ⟨pair n,reflection_lower n,le_rfl⟩

theorem both_truth_pto :
    woPTO arithmeticTruth (Set.range F) = Ordinal.type OneY.Numeric.GeneratedLt ∧
    woPTO arithmeticTruth (Set.range G) = Ordinal.type OneY.Numeric.GeneratedLt :=
  ⟨reflection_truth_pto,geometric_truth_pto⟩

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.both_truth_pto
