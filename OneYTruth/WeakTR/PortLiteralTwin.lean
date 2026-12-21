import OneYTruth.WeakTR.PortLiteralOutside

/-! A full match rolls forward even when the word just loses its final column. -/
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


theorem full_replay (h : twins m i j 0 0) (g : Child m j q) :
    ∃ v, Child m i v ∧ twins m v q 0 0 := by
  have l : 0 < Script.width m j := List.length_pos_iff.mpr (expr_step g).1
  refine mirror h g l ?_
  rcases (shape m j).toShape.classify (expr_step g).1 with
    r|⟨_,_,p,_⟩|⟨_,_,_,p⟩|⟨_,_,_,_,p⟩
  · left
    rw [Script.width,(expr_step g).2]
    change (expandValues _ _ _).length + 1 = _
    rw [expandValues_of_no_parent _ _ _ r,List.length_take,min_eq_left (Nat.sub_le _ _)]
    unfold Script.width at *
    omega
  · exact .inr (withinCut_iff.mpr (.inl ⟨_,_,Nat.zero_le _,p⟩))
  · exact .inr (withinCut_iff.mpr (.inr ⟨_,Nat.zero_le _,p.hit⟩))
  · exact .inr (withinCut_iff.mpr (.inr ⟨_,Nat.zero_le _,p⟩))

theorem lone_block (h : twins m i j 0 (Script.width m p)) (d : panelCheck m p j 0 0)
    (l : Script.width m i = 1) (u : atHeight m i 0 = 0) (st : Child m j q) :
    twins m p q 0 0 := by
  have v := h.2.1
  have t : Script.width m p < Script.width m j := by omega
  have f : last (expr m j) = 0 + Script.width m p := by unfold last;rw [← Script.width];omega
  rw [atHeight_eq (by omega : 0 < Script.width m i)] at u
  have e : ht (expr m j) (last (expr m j)) = 0 := by
    rw [f,(twins_iff.mp h).height le_rfl (show 0 < Script.width m i by omega),u]
  have no : par (expr m j) 0 (last (expr m j)) = none := by
    cases r : par (expr m j) 0 (last (expr m j)) with
    | none => rfl
    | some z =>
      have a := (floor_le (show anc (expr m j) 0 z _ from .direct r)).2
      omega
  apply twins_iff.mpr
  rw [(expr_step st).2]
  refine (held_first (panelCheck_iff.mp d) t (shape m j) _).tail ?_
  change (expandValues _ _ _).length = _
  rw [expandValues_of_no_parent _ _ _ no,List.length_take,min_eq_left (Nat.sub_le _ _)]
  exact f.trans (by simp [Script.width])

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
