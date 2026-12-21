import OneYTruth.WeakTR.PortMatchInstall

/-! Reading positions for normal and solid chips, and real payments at exits. -/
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


def CanPay (f l u j : Obj A) :=
  MayRead f l u j ∨ Kind l u (exitT A) ∧ j = tag₁ A

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.canPay (h : Aligned L d f f') :
    CanPay f l₀ u j ↔ CanPay f' l₀ u j := by
  unfold CanPay
  rw [h.may]

theorem may_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (u₀ : Shown B Γ l) (j₀ : Shown B Γ α) :
    Defined B Γ (fun τ => MayRead (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (Defined.and (kind_def s l₀ u₀ (Expr.const _ (normal A)))
      (sizeAt_def s f₀ u₀ j₀))
    (Defined.and (kind_def s l₀ u₀ (Expr.const _ (solid A)))
      (by
        refine exObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (Defined.and (sizeAt_def s (f₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) h1)
          (span_def s (Expr.const _ (zero A)) h1 (j₀.comp (m1.ground B)))))))

theorem canPay_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (u₀ : Shown B Γ l) (j₀ : Shown B Γ α) :
    Defined B Γ (fun τ => CanPay (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (may_def s f₀ l₀ u₀ j₀)
    (Defined.and (kind_def s l₀ u₀ (Expr.const _ (exitT A)))
      (Defined.arithmetic s (j₀.eq (Expr.const _ (tag₁ A))))))

#print axioms canPay_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
