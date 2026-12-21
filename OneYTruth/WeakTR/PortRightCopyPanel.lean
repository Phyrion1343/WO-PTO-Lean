import OneYTruth.WeakTR.PortRightBasinStamp

/-! Move both interval ends with the real address map. The same history still witnesses the entire translated string. -/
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

theorem copy_panel (m : ℕ) (ι j k r x u z v i b : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (pay : Script.Internal.Pays A m ι k r x)
    (kind : k = A.raw.zero ∨ k = digit A 1 ∧ r = A.raw.zero ∧
      B.test lessIndex A.raw.zero ((heightNo ht₀ m).eval A ι x))
    (bas : HasBasin A m ι v (Script.Internal.plus ht₀ A (digit A 3) b)
        (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b))
    (panel : FitsPanel A m i ι (digit A 3) b)
    (l : B.test lessIndex x (Script.Internal.plus ht₀ A (digit A 3) b))
    (w : ¬B.test lessIndex u (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b))
    (c : ¬B.test lessIndex ((countNo ht₀ m).app j) z) :
    ∃ d, HasBasin A m j (moveTo ht₀ A m ι z v) (Script.Internal.plus ht₀ A (digit A 3) d)
      (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) d) ∧ FitsPanel A m i j (digit A 3) d ∧
      Script.Internal.plus ht₀ A (digit A 3) d =
        moveTo ht₀ A m ι z (Script.Internal.plus ht₀ A (digit A 3) b) ∧
      Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) d =
        moveTo ht₀ A m ι z (Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let V6 := variableAt B 6
  let V7 := variableAt B 7
  let V8 := variableAt B 8
  let V9 := variableAt B 9
  let V10 := variableAt B 10
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V5.succ A)).imp ((V0.pays V2 V3 V4 A m).imp (((V2.eq (nullAt A)).or ((V2.eq (constAt A 1)).and ((V3.eq (nullAt A)).and ((nullAt A).lt (V0.call V4 (heightNo ht₀ m) A))))).imp ((basinTerm V0 V7 ((constAt A 3).call V9 (addNo ht₀) A) ((V8.use (widthNo ht₀ m)).call V9 (addNo ht₀) A) A m).imp ((panelTerm V8 V0 (constAt A 3) V9 A m).imp ((V4.lt ((constAt A 3).call V9 (addNo ht₀) A)).imp ((V5.lt ((V8.use (widthNo ht₀ m)).call V9 (addNo ht₀) A)).not.imp (((V1.use (countNo ht₀ m)).lt V6).not.imp (((basinTerm V1 (shiftTerm ht₀ V0 V6 V7 A m) ((constAt A 3).call V10 (addNo ht₀) A) ((V8.use (widthNo ht₀ m)).call V10 (addNo ht₀) A) A m).and ((panelTerm V8 V1 (constAt A 3) V10 A m).and ((((constAt A 3).call V10 (addNo ht₀) A).eq (shiftTerm ht₀ V0 V6 ((constAt A 3).call V9 (addNo ht₀) A) A m)).and (((V8.use (widthNo ht₀ m)).call V10 (addNo ht₀) A).eq (shiftTerm ht₀ V0 V6 ((V8.use (widthNo ht₀ m)).call V9 (addNo ht₀) A) A m))))).ex 10))))))))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then k else if n = 3 then r else if n = 4 then x else if n = 5 then u else if n = 6 then z else if n = 7 then v else if n = 8 then i else if n = 9 then b else A.raw.zero
  refine test₀.send ht₀ ?_ τ st wd pay kind bas panel l w c
  intro σ e n p h t f l w c
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 5)+1 at n
  change Script.atRoot m (σ 0) = some ((σ 2),(σ 3),(σ 4)) at p
  change (σ 2) = 0 ∨ (σ 2) = 1 ∧ (σ 3) = 0 ∧ 0 < Script.atHeight m (σ 0) (σ 4) at h
  change whole m (σ 0) (σ 7) (3+(σ 9)) (Script.width m (σ 8) + (σ 9)) at t
  change panelCheck m (σ 8) (σ 0) 3 (σ 9) at f
  change (σ 4) < 3+(σ 9) at l
  change ¬ (σ 5) < Script.width m (σ 8) + (σ 9) at w
  change ¬ Script.digit m (σ 1) < (σ 6) at c
  have r := imprint_child e n p h t l (not_lt.mp w) (not_lt.mp c)
  change ∃ d, whole m (σ 1) (relocate m (σ 0) (σ 6) (σ 7)) (3+d) (Script.width m (σ 8) + d) ∧
    panelCheck m (σ 8) (σ 1) 3 d ∧ 3+d = relocate m (σ 0) (σ 6) (3+(σ 9)) ∧
    Script.width m (σ 8) + d = relocate m (σ 0) (σ 6) (Script.width m (σ 8) + (σ 9))
  refine ⟨(σ 9)+(σ 6)*((σ 5)-(σ 4)),?_,panelCheck_iff.mpr (r.panel (panelCheck_iff.mp f) rfl rfl),?_,?_⟩
  · rw [← Nat.add_assoc,← Nat.add_assoc,whole_iff]
    exact r.basin (whole_iff.mp t)
  · rw [r.shift _ le_rfl,Nat.add_assoc]
  rw [r.shift _ t.2.1,Nat.add_assoc]

#print axioms copy_panel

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
