import OneYTruth.WeakTR.PortRightLive

/-! A prefix of any admissible width at least four is an actual history obtained by zero steps. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}

theorem native_panel (v : 4 ≤ n) (w : n ≤ Script.width m i) :
    ∃ p, Script.width m p = n ∧ panelCheck m p i 3 0 := by
  suffices ∀ j, panelCheck m j i 3 0 → n ≤ Script.width m j →
      ∃ p, Script.width m p = n ∧ panelCheck m p i 3 0 from
    this i ⟨by omega,by omega,fun y _ => .inr ⟨rfl,rfl,fun _ _ => rfl⟩⟩ w
  intro j h t
  induction j using WellFounded.induction (measure (Script.width m)).wf with
  | h j ih =>
    rcases t.eq_or_lt with e|l
    · exact ⟨_,e.symm,h⟩
    obtain ⟨p,k,z⟩ := choose_native m j 0
      (List.length_pos_iff.mp (show 0 < Script.width m j by omega))
    obtain ⟨a,b⟩ := shorter_panel h (by omega) k z
    exact ih p (show Script.width m p < Script.width m j by omega) a (by omega)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1300000 in
theorem first_chip (m : ℕ) : Seed.Chip (Seed.F m) 3 1 1 0 0 :=
  chip_copy (b:=0) (c:=3) (h:=1) (z:=1) (lo:=0) (q:=0) (Nat.zero_le m)
    (by decide) ⟨rfl,rfl,rfl,by intro r l j; omega⟩

#print axioms native_panel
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
