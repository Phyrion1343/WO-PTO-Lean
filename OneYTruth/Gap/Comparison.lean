import OneYTruth.Gap.CompCompiler
import OneYTruth.Gap.AuxRecursor

/-! The remaining premise is a single uniform script per finite dimension.
The choice of script precedes the choice of the arithmetic model. -/
namespace OmegaY.PTO.Gap.Aux
def HasInterpretation (k : ℕ) : Prop :=
  ∃ f : Script.Form (k+1), Interprets (Script.laws f) k

theorem comparison_of_scripts (h : ∀ k, HasInterpretation k) :
    (∀ k, Original.pto k ≤ b (k+3) ∧ Original.pto k < omegaType) ∧
      (⨆ k, Original.pto k) = omegaType := by
  apply comparison
  intro k
  obtain ⟨f,g⟩ := h k
  exact ⟨2,1,Script.laws f,g,compiles _⟩

#print axioms comparison_of_scripts
end OmegaY.PTO.Gap.Aux
