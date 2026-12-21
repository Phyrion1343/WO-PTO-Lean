import OneYTruth.WeakTR.PortCore

/-! The common moves in §1 and the single-root lock of §2.1. The split parameter counts extra copies. -/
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


def SplitMove (o d p f l z : Obj A) :=
  ∃ x m a, (o = tag₁ A ∧ x = zero A → a = zero A) ∧ Divide d p f l x m a z

def RealMove (o p f l u z : Obj A) :=
  ∃ x j t n, CanPay f l u j ∧ Link f j u x ∧ ¬(o = tag₁ A ∧ x = zero A ∧ j = tag₁ A) ∧
    mem (zero A) n ∧ ListAt f u x j n t ∧ Result p f l u x j t z

def ResetAt (o f l u : Obj A) :=
  (o ≠ tag₁ A ∧ ∀ i x, ¬Link f i u x) ∨
  (o = tag₁ A ∧ CanPay f l u (tag₁ A) ∧ Link f (tag₁ A) u (zero A))

def BareMove (o d p f l u z : Obj A) :=
  Erase p f l u z ∨ RealMove o p f l u z ∨ (∃ x c, HeatStep d p f l u x c z) ∨
  ResetAt o f l u ∧ ∃ m, IsOrd m ∧ Delta p f l u m z

theorem splitMove_def (o₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => SplitMove (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.imp (Defined.and (Defined.arithmetic s ((o₀.comp ((m1.trans (m2.trans m3)).ground B)).eq (Expr.const _ (tag₁ A))))
          (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq (Expr.const _ (zero A)))))
        (Defined.arithmetic s (h3.eq (Expr.const _ (zero A)))))
      (divide_def s (d₀.comp ((m1.trans (m2.trans m3)).ground B)) (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3 (z₀.comp ((m1.trans (m2.trans m3)).ground B)))))

theorem realMove_def (o₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (u₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => RealMove (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (canPay_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)))
      (Defined.and (link_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)))
      (Defined.and (Defined.neg (Defined.and (Defined.arithmetic s ((o₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq (Expr.const _ (tag₁ A))))
        (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans m4)).ground B)).eq (Expr.const _ (zero A))))
        (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).eq (Expr.const _ (tag₁ A)))))))
      (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem h4))
      (Defined.and (listAt_low s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) h4 (h3.comp (m4.ground B)))
      (result_low s (p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))

theorem resetAt_def (o₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ResetAt (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (Defined.and ((Defined.arithmetic s (o₀.eq (Expr.const _ (tag₁ A))))).neg
      (by
        refine allObj s ?_
        intro X1 C1 π1 m1 v1 h1
        refine allObj s ?_
        intro X2 C2 π2 m2 v2 h2
        exact ((link_def s (f₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (u₀.comp ((m1.trans m2).ground B)) h2)).neg))
    (Defined.and (Defined.arithmetic s (o₀.eq (Expr.const _ (tag₁ A))))
      (Defined.and (canPay_def s f₀ l₀ u₀ (Expr.const _ (tag₁ A)))
      (link_def s f₀ (Expr.const _ (tag₁ A)) u₀ (Expr.const _ (zero A))))))

theorem bareMove_def (o₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => BareMove (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.or (erase_def s p₀ f₀ l₀ u₀ z₀)
    (Defined.or (realMove_def s o₀ p₀ f₀ l₀ u₀ z₀)
    (Defined.or (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (heatStep_def s (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (f₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (u₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (z₀.comp ((m1.trans m2).ground B))))
    (Defined.and (resetAt_def s o₀ f₀ l₀ u₀)
      (by
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s (h3.ordinal))
          (delta_def s (p₀.comp (m3.ground B)) (f₀.comp (m3.ground B)) (l₀.comp (m3.ground B)) (u₀.comp (m3.ground B)) h3 (z₀.comp (m3.ground B)))))))))

#print axioms bareMove_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
