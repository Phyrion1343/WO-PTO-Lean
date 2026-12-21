import OneYTruth.WeakTR.PortRightContinueModel

/-! A nonempty gate has a real zero child. Consequently its work rank is already above the empty mark. -/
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

theorem erase_work (m : ℕ) (i : N) (l : mem (slot A 4) (width ht₀ A m i)) :
    ∃ p, WorkStep ht₀ A m i p ∧ (countNo ht₀ m).app p = A.raw.zero := by
  suffices ∃ p, B.test (stepIndex m) i p ∧ (countNo ht₀ m).app p = A.raw.zero by
    obtain ⟨p,h,z⟩ := this
    exact ⟨p,⟨h,l,.inl z⟩,z⟩
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let test₀ := (((constAt A 4).lt (V0.use (widthNo ht₀ m))).imp (((V0.rel V1 (stepIndex m)).and ((V1.use (countNo ht₀ m)).eq (nullAt A))).ex 1))
  let τ (n : ℕ) := if n = 0 then i else A.raw.zero
  refine test₀.send ht₀ ?_ τ ((SetTree.lt_num _ _ _).mp l)
  intro σ w
  change 4 < Script.width m (σ 0) at w
  change ∃ p, ACA.standard (stepIndex m) (σ 0) p ∧ Script.digit m p = 0
  rw [step_std]
  exact choose_native _ _ _ (List.length_pos_iff.mp (show 0 < Script.width m (σ 0) by omega))

theorem panel_tail (m : ℕ) (i j a b : N)
    (p : FitsPanel A m i j a b)
    (e : Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b = (widthNo ht₀ m).app j) :
    MatchTail A m i j a b := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((panelTerm V0 V1 V2 V3 A m).imp ((((V0.use (widthNo ht₀ m)).call V3 (addNo ht₀) A).eq (V1.use (widthNo ht₀ m))).imp (V0.tailTest V1 V2 V3 A m)))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then a else b
  refine test₀.send ht₀ ?_ τ p e
  intro σ h w
  exact ⟨h.1,w.symm,h.2.2⟩

theorem tail_panel (m : ℕ) (i j a b : N)
    (p : MatchTail A m i j a b) :
    FitsPanel A m i j a b ∧
      Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b = (widthNo ht₀ m).app j := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((V0.tailTest V1 V2 V3 A m).imp ((panelTerm V0 V1 V2 V3 A m).and (((V0.use (widthNo ht₀ m)).call V3 (addNo ht₀) A).eq (V1.use (widthNo ht₀ m)))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then a else b
  refine test₀.send ht₀ ?_ τ p
  intro σ h
  exact ⟨⟨h.1,h.2.1.ge,h.2.2⟩,h.2.1.symm⟩

#print axioms erase_work
#print axioms tail_panel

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
