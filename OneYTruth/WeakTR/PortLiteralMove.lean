import OneYTruth.WeakTR.PortLiteralExtremity

/-! Move within the last literal block, with exactly the same choice in both histories. -/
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


theorem last_move (pre : panelCheck m p j 0 0) (t₀ : twins m i j 0 (Script.width m p))
    (d : Child m j q) (in₀ : withinCut m i 0) :
    panelCheck m p q 0 0 ∧ ∃ v, Child m i v ∧ Script.digit m v = Script.digit m q ∧
      twins m v q 0 (Script.width m p) := by
  have a := withinCut_iff.mp in₀
  have l : 0 < Script.width m i := by
    rcases a with ⟨_,_,_,h⟩|⟨_,_,h⟩ <;>
      exact ((Nat.zero_le _).trans_lt (left_of_hit h)).trans_le (Nat.sub_le _ _)
  have u : Script.width m p < Script.width m j := by rw [t₀.2.1];omega
  obtain ⟨v,g,e⟩ := choose_native m i (Script.digit m q) (List.length_pos_iff.mp l)
  refine ⟨panelCheck_iff.mpr ?_,v,g,e,twins_iff.mpr ?_⟩
  · rw [(expr_step d).2]
    exact held_first (panelCheck_iff.mp pre) u (shape m j) _
  rw [(expr_step d).2,(expr_step g).2,e]
  exact (twins_iff.mp t₀).next (shape m i) (shape m j) a _

theorem split_move (t₀ : twins m i j 0 (Script.width m p))
    (d : Child m j q) (g : Child m j r) (l : Script.digit m q = Script.digit m r+1)
    (a : 0 < Script.width m i) (z : atRoot m i = some (0,0,0)) :
    panelCheck m r q 0 0 ∧ ∃ v, Child m i v ∧ Script.digit m v = 0 ∧
      twins m v q 0 (Script.width m r) := by
  rw [atRoot_iff a] at z
  obtain ⟨v,h,e⟩ := choose_native m i 0 (List.length_pos_iff.mp a)
  have t := last_match z (twins_iff.mp t₀) (shape m i) (shape m j) (Script.digit m r)
  refine ⟨panelCheck_iff.mpr ?_,v,h,e,twins_iff.mpr ?_⟩
  · rw [(expr_step d).2,(expr_step g).2,l];exact t.1
  rw [Script.width,(expr_step d).2,(expr_step g).2,(expr_step h).2,l,e]
  exact t.2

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
