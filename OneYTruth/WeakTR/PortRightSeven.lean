import OneYTruth.WeakTR.PortRightSevenNative

/-! Realize the initial four-column side branch as its own work history. -/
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
theorem take_seven (m : ℕ) (i : N) (v : Le (slot A 7) (width ht₀ A m i)) :
    ∃ p, width ht₀ A m p = slot A 7 ∧ FitsPanel A m p i (digit A 3) A.raw.zero := by
  suffices ∃ p, (widthNo ht₀ m).app p = digit A 7 ∧ FitsPanel A m p i (digit A 3) A.raw.zero by
    obtain ⟨p,h,q⟩ := this
    exact ⟨_,congrArg (num A) h,q⟩
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let test₀ := (((V0.use (widthNo ht₀ m)).lt (constAt A 7)).not.imp ((((V1.use (widthNo ht₀ m)).eq (constAt A 7)).and (panelTerm V1 V0 (constAt A 3) (nullAt A) A m)).ex 1))
  let τ (n : ℕ) := if n = 0 then i else A.raw.zero
  refine test₀.send ht₀ ?_ τ ((le_num _ _ _).mp v)
  intro σ l
  change ¬Script.width m (σ 0) < 7 at l
  change ∃ p, Script.width m p = 7 ∧ panelCheck m p (σ 0) 3 0
  exact native_panel (by decide) (not_lt.mp l)

theorem first_anchor (M : ℕ) : ∃ p, width ht₀ A M p = slot A 7 ∧
    Anchored ht₀ A M p A.raw.zero := by
  have v : Le (slot A 7) (width ht₀ A M A.raw.zero) := by
    rw [width_initial]
    exact (Local.Diagram.slot_le _ _ _).mpr (by omega)
  obtain ⟨_,w,p⟩ := take_seven ht₀ A M _ v
  have t : 3 < (Seed.F M).values.length := by rw [theta_width]; omega
  exact ⟨_,w,⟨chip_stats ht₀ A (first_chip M) t,chip_base ht₀ A (first_chip M) t⟩,v,p⟩
#print axioms first_anchor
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
