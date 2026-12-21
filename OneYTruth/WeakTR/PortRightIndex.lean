import OneYTruth.WeakTR.PortRightChip

/-! Zero-based columns: q has index 7 in the actual word, and index 0 in the projected game. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
def floorIndex (i : ℕ) := if i % 3 = 1 then 0 else i-1
def shoulder (i : ℕ) := if i % 3 = 0 then 1 else 2
def tipIndex (i : ℕ) := if i % 3 = 0 then 1 else 2

theorem old_point {i : ℕ} (v : i < length (M+1)) :
    7+i < (Seed.F M).values.length := by
  unfold length at v
  rw [theta_width]
  omega

theorem first_packet {i : ℕ} (v : i < length (M+1)) (l : 0 < i) :
    Seed.Chip (Seed.F M) (7+i) (shoulder i+1) (tipIndex i) (7+floorIndex i) 7 := by
  have m : (i-1)/3 ≤ M := by unfold length at v; omega
  obtain ⟨_,h,g,t⟩ := Seed.packets m
  rw [Seed.f_eq] at h
  rw [Seed.g_eq,Seed.f_eq] at g
  rw [Seed.t_eq,Seed.g_eq] at t
  rcases (show i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 by omega) with e|e|e
  · simp only [shoulder,tipIndex,floorIndex,e,if_true,if_neg (by decide : 0 ≠ 1)]
    convert t using 1 <;> omega
  · simp only [shoulder,tipIndex,floorIndex,e,if_true,if_neg (by decide : 1 ≠ 0)]
    convert h using 1
    omega
  simp only [shoulder,tipIndex,floorIndex,e,if_neg (by decide : 2 ≠ 0),if_neg (by decide : 2 ≠ 1)]
  convert g using 1 <;> omega

theorem AtStart.unique (A : Numbers B) (M : ℕ) : Single (AtStart A M) := by
  rintro i x y ⟨_,_,rfl,rfl⟩ ⟨_,_,e,rfl⟩
  obtain rfl := slot_inj e
  rfl

theorem AtStart.order (p : AtStart A M i x) (q : AtStart A M j y) :
    mem i j ↔ mem x y := by
  obtain ⟨_,_,rfl,rfl⟩ := p
  obtain ⟨_,_,rfl,rfl⟩ := q
  rw [slot_lt,slot_lt]
  omega
end

#print axioms first_packet

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
