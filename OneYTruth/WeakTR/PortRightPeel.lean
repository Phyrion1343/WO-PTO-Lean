import OneYTruth.WeakTR.PortRightTailInside

/-! A direct gate spends the zero child of its registered work history before the host is copied. -/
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

theorem shorter_panel (p₀ : panelCheck m i j 3 b) (v : 4 < Script.width m i)
    (st : Child m i p) (z : Script.digit m p = 0) :
    panelCheck m p j 3 b ∧ Script.width m p+1 = Script.width m i := by
  have e := (expr_step st).2
  rw [z] at e
  have l : Script.width m p+1 = Script.width m i := by
    rw [Script.width,e,zero_width (shape m i)
      (by change 0 < Script.width m i;omega)]
    unfold last
    rw [← Script.width]
    omega
  have t := panelCheck_iff.mp p₀
  refine ⟨panelCheck_iff.mpr ⟨by change 3 ≤ Script.width m p;omega,?_,?_⟩,l⟩
  · exact (Nat.add_le_add_right (show Script.width m p ≤ Script.width m i by omega) b).trans t.size
  intro y a w
  change y < Script.width m p at w
  rw [e,← signature_fixed (frozen (expr m i) 0)
    (show y < last (expr m i) by unfold last;rw [← Script.width];omega)]
  exact t.sign _ a (show y < Script.width m i by omega)

theorem peel_string (g : whole m j x a (Script.width m j)) (v : a ≤ y)
    (t : Script.width m j = y+1) : whole m j x a y :=
  ⟨g.1,v,by omega,fun z l => g.2.2.2 z (by omega)⟩

#print axioms shorter_panel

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
