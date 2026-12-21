import OneYTruth.WeakTR.PortHeatRows

/-! The ticket at a retained row and the common series of tickets inserted at the pivot (§5.3). -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable {r₂ : Obj A}

def Adjust (f l r x reds r' y k i w w' : Obj A) :=
  (Cone f l r x y ∧ Le r i ∧ ¬mem x reds ∧ ShiftRow r' k w w') ∨
  ((¬Cone f l r x y ∨ mem i r ∨ mem x reds) ∧ w' = w)

def Fresh (F : N → Obj A) (r k j w : Obj A) :=
  ∃ t t', mem t k ∧ Plus r t j ∧ Register.Later t t' ∧ Time F t' w

def HeatTick (F : N → Obj A) (f l r x reds r' m₀ tickets k y j m w : Obj A) :=
  (Cone f l r x y ∧ m = m₀ ∧ Fresh F r k j w) ∨
  (∃ i v, Retain f l r x y k i j ∧ Tick tickets y i m v ∧ Adjust f l r x reds r' y k i v w)

theorem retain_low (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (r₀ : Shown B Γ l) (x₀ : Shown B Γ α) (y₀ : Shown B Γ β) (k₀ : Shown B Γ γ) (i₀ : Shown B Γ δ) (j₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Retain (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (cone_def s f₀ l₀ r₀ x₀ y₀)
      (shiftRow_low s r₀ k₀ i₀ j₀))
    (Defined.and ((cone_def s f₀ l₀ r₀ x₀ y₀)).neg
      (Defined.arithmetic s (i₀.eq j₀))))

theorem fresh_low (idx : Indexed F) (r₀ : Shown B Γ p) (k₀ : Shown B Γ q) (j₀ : Shown B Γ l) (w₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Fresh F (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (k₀.comp ((m1.trans m2).ground B))))
      (Defined.and (plus_low s (r₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (j₀.comp ((m1.trans m2).ground B)))
      (Defined.and (Register.later_def s (h1.comp (m2.ground B)) h2)
      (time_low s idx h2 (w₀.comp ((m1.trans m2).ground B)))))))

theorem adjust_low (f l₀ r x reds r' : Obj A) (y₀ : Shown B Γ p) (k₀ : Shown B Γ q) (i₀ : Shown B Γ l) (v₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Adjust f l₀ r x reds r' (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (cone_def s (Expr.const _ f) (Expr.const _ l₀) (Expr.const _ r) (Expr.const _ x) y₀)
      (Defined.and (le_def s (Expr.const _ r) i₀)
      (Defined.and ((Defined.arithmetic s ((Expr.const _ x).mem (Expr.const _ reds)))).neg
      (shiftRow_low s (Expr.const _ r') k₀ v₀ w₀))))
    (Defined.and (Defined.or ((cone_def s (Expr.const _ f) (Expr.const _ l₀) (Expr.const _ r) (Expr.const _ x) y₀)).neg
        (Defined.or (Defined.arithmetic s (i₀.mem (Expr.const _ r)))
        (Defined.arithmetic s ((Expr.const _ x).mem (Expr.const _ reds)))))
      (Defined.arithmetic s (w₀.eq v₀))))

theorem heatTick_low (idx : Indexed F) (f l₀ r x reds r' price tickets : Obj A) (k₀ : Shown B Γ p) (y₀ : Shown B Γ q) (j₀ : Shown B Γ l) (m₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => HeatTick F f l₀ r x reds r' price tickets (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (cone_def s (Expr.const _ f) (Expr.const _ l₀) (Expr.const _ r) (Expr.const _ x) y₀)
      (Defined.and (Defined.arithmetic s (m₀.eq (Expr.const _ price)))
      (fresh_low s idx (Expr.const _ r) k₀ j₀ w₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (retain_low s (Expr.const _ f) (Expr.const _ l₀) (Expr.const _ r) (Expr.const _ x) (y₀.comp ((m1.trans m2).ground B)) (k₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (j₀.comp ((m1.trans m2).ground B)))
        (Defined.and (tick_low s (Expr.const _ tickets) (y₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (m₀.comp ((m1.trans m2).ground B)) h2)
        (adjust_low s f l₀ r x reds r' (y₀.comp ((m1.trans m2).ground B)) (k₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (w₀.comp ((m1.trans m2).ground B)))))))


#print axioms heatTick_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
