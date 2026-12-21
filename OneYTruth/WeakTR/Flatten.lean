import OneYTruth.WeakTR.Sound
import OneYTruth.WeakTR.Reify

/-! Conservativity at recursive well-ordering assertions, with arbitrary Henkin number and real sorts. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

theorem iff_basis (P : Presentation) :
    proves false P ↔ ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O]
      (B : Structure N R O), Basis B → Induct B.sets (B.test (indexOf P.index)) := by
  constructor
  · intro d N R O _ _ _ B s
    letI := classes_nonempty s
    exact (expand_model s).induct d
  intro h
  apply prove
  intro N R O _ _ _ B s
  exact h B (reduce_model s)

#print axioms iff_basis
end Flat

end OneY.WeakTR.Source
