import OneYTruth.Gap.SetTreeCases
import OneYTruth.Gap.ScriptReads

/-! One script, chosen before inspecting the model, works on either
side of the internal constructibility dichotomy. -/
namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct Uniform HeadClock HeadClock.OldDef HeadClock.OldDef.Hist
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open SetTree.Build.Relative

variable {K : ℕ} {N R O : Type} {F : Body K}

theorem interpret (e : Elementary F) (u : Promotes F) : HasInterpretation K := by
  obtain ⟨q,t⟩ := timed e
  refine ⟨q,?_⟩
  intro N R O n r o ord C g
  obtain ⟨D⟩ := g.arithmetic
  rcases dichotomy D with h|⟨a,h⟩
  · let d := Classical.arbitrary O
    let L := classHead g D
    let B : Base := ⟨_,L.rel g,L.head g⟩
    let G : Copy B.H C D := L.inside g
    exact classPromote g h u ⟨_,reads g d L,
      t.solution (B:=B) g d G.j G.injective G.faithful (classRange g h)⟩
  exact secondPromote g h e u


theorem comparison_of_processes (u : ∀ k, ∃ F : Body k, Elementary F ∧ Promotes F) :
    (∀ k, Original.pto k ≤ b (k+3) ∧ Original.pto k < omegaType) ∧
      (⨆ k, Original.pto k) = omegaType := by
  apply comparison_of_scripts
  intro k
  obtain ⟨_,e,v⟩ := u k
  exact interpret e v

#print axioms interpret
#print axioms comparison_of_processes

end OmegaY.PTO.Gap.Aux.Script
