import OneYTruth.WeakTR.PortLiteralClean

/-! The lower labels either lose one three or stay at the same k and follow their C₀ rank. The last remaining gate only allows deletion. -/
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


theorem no_inside (l : Script.width m i ≤ k+1) (u : withinCut m i k) : False := by
  have t : k < last (expr m i) := by
    rcases withinCut_iff.mp u with ⟨_,_,v,h⟩|⟨_,v,h⟩ <;> exact v.trans_lt (left_of_hit h)
  unfold last at t
  unfold Script.width at l
  omega

theorem step_width (h : Child m i q) (g : Script.digit m q = 0) :
    Script.width m q + 1 = Script.width m i := by
  have l := List.length_pos_iff.mpr (expr_step h).1
  rw [Script.width,(expr_step h).2,g,zero_width (shape m i) l]
  unfold last Script.width
  omega

theorem clean.stays (r : clean m i k) (l : k < Script.width m i)
    (p : Child m i q) (h : Script.digit m q = 0 ∨ withinCut m i k) :
    clean m q k ∧ (Script.width m q = k ∨ k < Script.width m q ∧ k+1 < Script.width m i) := by
  have b := whole_iff.mp (active_step r.1 l p (h.imp_left (step_width p)))
  have g := (clean_iff.mp r).1
  have t := b.2.1
  refine ⟨clean_iff.mpr ⟨?_,b⟩,?_⟩
  · unfold Script.width at t
    rw [(expr_step p).2] at t ⊢
    exact g.hold (by unfold last;unfold Script.width at l;omega) t
  rcases t.eq_or_lt with e|e
  · exact .inl e.symm
  refine .inr ⟨e,?_⟩
  by_contra! v
  have f := step_width p (h.resolve_right (no_inside v))
  omega

theorem three_step (r : clean m i (k+1)) (w : Script.width m i = k+1) (l : 0 < k) :
    withinCut m i 0 ∧ ∀ q, Child m i q → clean m q k ∧
      (Script.width m q = k ∨ k < Script.width m q ∧ 0 < Script.digit m q) := by
  have b := (clean_iff.mp r).1
  have z : last (expr m i) = k := by unfold last;rw [← Script.width,w];omega
  have h := (b.leaf k l (Nat.lt_succ_self _)).hit z.symm
  refine ⟨withinCut_iff.mpr (.inr ⟨_,le_rfl,h⟩),?_⟩
  intro q p
  have d : Threes (expr m i) k := ⟨l,(Nat.le_succ k).trans b.size,b.root,b.tip,
    fun x a t => b.leaf _ a (by omega)⟩
  rcases Nat.eq_zero_or_pos (Script.digit m q) with e|e
  · have u : Script.width m q = k := by have := step_width p e;omega
    refine ⟨clean_iff.mpr (Threes.empty ?_ u),.inl u⟩
    unfold Script.width at u
    rw [(expr_step p).2] at u ⊢
    exact d.hold z.ge u.ge
  have g : Pattern (expr m q) k k (Script.digit m q-1) := by
    rw [(expr_step p).2]
    simpa only [Nat.sub_add_cancel e] using b.pattern l w (Script.digit m q-1)
  have v : k < Script.width m q := by
    rw [Script.width,g.size]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) l)
  refine ⟨clean_iff.mpr ⟨?_,g.covers⟩,.inr ⟨v,e⟩⟩
  rw [Script.width,(expr_step p).2] at v
  rw [(expr_step p).2]
  exact d.hold z.ge v.le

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
