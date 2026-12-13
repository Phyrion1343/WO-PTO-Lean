import OneYTruth.ACA.TruthLower
import OneYTruth.ACA.RawSyntax

/-!
# Eliminating true arithmetic from cofinal lower bounds

Each finite proof uses only finitely many first-order truths. We move them
to the hypotheses, then apply a guarded order construction. The order
presented by the new proof may be larger than the one used to obtain the
cofinal lower bound.
-/
namespace OneY.PairPTO.ACA.Second
open Calibration

variable {Γ : Set Formula} {A : Presentation}

theorem finite_truth {p : Formula} (d : Derives arithmeticTruth Γ p) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
      Derives (theory rawBase) (Γ ∪ s) p := by
  have lift : Derives (theory rawBase) (Γ ∪ numberTruth) p := by
    induction d with
    | base h =>
      change Base numberTruth _ at h
      cases h with
      | number a => exact .hyp (.inr a)
      | induction => exact .base Base.induction
      | comp a b => exact .base (Base.comp a b)
    | hyp h => exact .hyp (.inl h)
    | rule r _ ih => exact .rule r ih
  obtain ⟨t,fin,sub,d'⟩ := lift.support
  refine ⟨t ∩ numberTruth,fin.inter_of_left _,Set.inter_subset_right,d'.mono ?_⟩
  intro q hq
  exact (sub hq).imp_right fun hn => ⟨hq,hn⟩

/-- The input from the guarded Kleene–Brouwer construction. -/
def TruthGuard : Prop :=
  ∀ (s : Set Formula), s.Finite → s ⊆ numberTruth →
    ∀ A : Presentation, NoSearch A.index →
      ∃ T : Presentation, A.otp ≤ T.otp ∧
        ∀ {N : Type} [Nonempty N] (W : Nat → N → N → Prop) (D : (N → Prop) → Prop),
        ModelOf rawBase W D →
        ((∀ p ∈ s, Valid W D p) → Induct D (W (indexOf A.index))) →
        Induct D (W (indexOf T.index))

theorem eliminate (guard : TruthGuard) (a : NoSearch A.index)
    (d : Proven arithmeticTruth Γ A) :
    ∃ T, Proven (theory rawBase) Γ T ∧ A.otp ≤ T.otp := by
  obtain ⟨s,fin,sub,d'⟩ := finite_truth d
  obtain ⟨T,le,ok⟩ := guard s fin sub A a
  refine ⟨T,?_,le⟩
  apply complete
  intro N i W D non base hyp
  apply induction_valid
  apply ok W D ⟨non,base⟩
  intro hs
  have v : Valid W D (inductionOn (indexOf A.index)) :=
    sound d' base (fun q h => Or.elim h (hyp q) (hs q))
  obtain ⟨U,hu⟩ := non
  let ρ := fun _ : Nat => Classical.arbitrary N
  exact (real_inductionOn ρ (fun _ => U) _).mp (v ρ _ fun _ => hu)

theorem both_pto_of_guard (guard : TruthGuard) :
    woPTO (theory rawBase) (Set.range F) = Ordinal.type OneY.Numeric.GeneratedLt ∧
    woPTO (theory rawBase) (Set.range G) = Ordinal.type OneY.Numeric.GeneratedLt := by
  obtain ⟨f,g⟩ := both_upper raw_correct
  constructor
  · refine exact_of_lower f pair_cofinal fun n => eliminate guard ?_ (reflection_lower n)
    unfold pair
    apply Presentation.family_noSearch
  · refine exact_of_lower g geom_cofinal fun n => eliminate guard ?_ (geometric_lower n)
    unfold geom
    apply Presentation.family_noSearch

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.both_pto_of_guard

