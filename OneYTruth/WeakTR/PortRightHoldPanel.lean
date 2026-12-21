import OneYTruth.WeakTR.PortRightCopyPanel

/-! A string before the removed terminal keeps its old interval and mark in the frozen prefix. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

open Numeric PairPTO PairPTO.Native
section
omit s [Nonempty R] [Nonempty O]
variable (A : Numbers B)
set_option maxHeartbeats 3600000

theorem hold_panel (m : ℕ) (ι j u v i b : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (n : ¬B.test lessIndex ((widthNo ht₀ m).app j) u)
    (bas : HasBasin A m ι v (Script.Internal.plus ht₀ A (digit A 3) b)
      (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b))
    (panel : FitsPanel A m i ι (digit A 3) b)
    (q : ¬B.test lessIndex u (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b)) :
    HasBasin A m j v (Script.Internal.plus ht₀ A (digit A 3) b)
      (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b) ∧ FitsPanel A m i j (digit A 3) b := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V2.succ A)).imp (((V1.use (widthNo ht₀ m)).lt V2).not.imp ((basinTerm V0 V3 ((constAt A 3).call V5 (addNo ht₀) A) ((V4.use (widthNo ht₀ m)).call V5 (addNo ht₀) A) A m).imp ((panelTerm V4 V0 (constAt A 3) V5 A m).imp ((V2.lt ((V4.use (widthNo ht₀ m)).call V5 (addNo ht₀) A)).not.imp ((basinTerm V1 V3 ((constAt A 3).call V5 (addNo ht₀) A) ((V4.use (widthNo ht₀ m)).call V5 (addNo ht₀) A) A m).and (panelTerm V4 V1 (constAt A 3) V5 A m))))))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then u else if n = 3 then v else if n = 4 then i else b
  refine test₀.send ht₀ ?_ τ st wd n bas panel q
  intro σ e d y h p l
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 2) + 1 at d
  change ¬ Script.width m (σ 1) < (σ 2) at y
  change whole m (σ 0) (σ 3) (3+(σ 5)) (Script.width m (σ 4) + (σ 5)) at h
  change panelCheck m (σ 4) (σ 0) 3 (σ 5) at p
  change ¬ (σ 2) < Script.width m (σ 4) + (σ 5) at l
  change whole m (σ 1) (σ 3) (3+(σ 5)) (Script.width m (σ 4) + (σ 5)) ∧ panelCheck m (σ 4) (σ 1) 3 (σ 5)
  rw [whole_iff,panelCheck_iff,Script.width,(Script.expr_step e).2]
  have t : Seed.last (Script.expr m (σ 0)) = (σ 2) := by unfold Seed.last;rw [← Script.width,d];omega
  have r := (whole_iff.mp h).still (n:=Script.digit m (σ 1)) (by rw [t];omega)
    (by rw [t,← (Script.expr_step e).2,← Script.width];omega)
  exact ⟨r.basin (whole_iff.mp h),r.panel (panelCheck_iff.mp p) rfl rfl⟩

#print axioms hold_panel

end

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
