import OneYTruth.WeakTR.PortOrdinary

/-! Private instructions of §3.1. The two tags refer to a complete locked state or to an entry of the old catalogue. -/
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


def StarMask (t b w z : Obj A) :=
  ∀ a c y, mem (triple a c y) z → mem (triple a c y) w ∨
    y = privateName t (zero A) ∧ Le c b ∧ ∀ i, Span a c i → AtPos w i (star A)

def Substitute (e w h z : Obj A) :=
  (Plain w ∧ w = z) ∨ ∃ m f g, Window e w m f g ∧ Plug f g h m e z

theorem sealed_low (t₀ : Shown B Γ p) (d₀ : Shown B Γ q) (r₀ : Shown B Γ l) (e₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Sealed (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (uniform_def s (Expr.const _ (zero A)) (d₀.comp ((m1.trans m2).ground B)) (Expr.const _ (formal A)) (h1.comp (m2.ground B)))
      (Defined.and (uniform_def s (d₀.comp ((m1.trans m2).ground B)) (e₀.comp ((m1.trans m2).ground B)) ((Expr.const _ (tag₁ A)).pair ((t₀.comp ((m1.trans m2).ground B)).pair (r₀.comp ((m1.trans m2).ground B)))) h2)
      (join_def s (h1.comp (m2.ground B)) h2 (w₀.comp ((m1.trans m2).ground B))))))

theorem locked_low (b₀ : Shown B Γ p) (w₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Locked (p τ) (q τ)) := by
  exact (Defined.and (word_low s (Expr.const _ (zero A)) b₀ w₀)
    (Defined.and (pos_def s w₀ (Expr.const _ (tag₁ A)) (Expr.const _ (head A)))
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (span_def s (Expr.const _ (tag₁ A)) (b₀.comp (m1.ground B)) h1)
        (pos_def s (w₀.comp (m1.ground B)) h1 (Expr.const _ (star A)))))))

theorem starMask_def (t₀ : Shown B Γ p) (b₀ : Shown B Γ q) (w₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => StarMask (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (Defined.arithmetic s (((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)).mem (z₀.comp ((m1.trans (m2.trans m3)).ground B))))
      (Defined.or (Defined.arithmetic s (((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)).mem (w₀.comp ((m1.trans (m2.trans m3)).ground B))))
        (Defined.and (Defined.arithmetic s (h3.eq ((Expr.const _ (tag₁ A)).pair ((t₀.comp ((m1.trans (m2.trans m3)).ground B)).pair (Expr.const _ (zero A))))))
          (Defined.and (le_def s (h2.comp (m3.ground B)) (b₀.comp ((m1.trans (m2.trans m3)).ground B)))
          (by
            refine allObj s ?_
            intro X4 C4 π4 m4 v4 h4
            exact (Defined.imp (span_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) h4)
              (pos_def s (w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) h4 (Expr.const _ (star A))))))))))

theorem substitute_def (e₀ : Shown B Γ p) (w₀ : Shown B Γ q) (h₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Substitute (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (Defined.and (plain_def s w₀)
      (Defined.arithmetic s (w₀.eq z₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.and (window_def s (e₀.comp ((m1.trans (m2.trans m3)).ground B)) (w₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3)
        (plug_def s (h2.comp (m3.ground B)) h3 (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (e₀.comp ((m1.trans (m2.trans m3)).ground B)) (z₀.comp ((m1.trans (m2.trans m3)).ground B))))))

theorem wordAt_low (b₀ : Shown B Γ p) (d₀ : Shown B Γ q) (r₀ : Shown B Γ l) (e₀ : Shown B Γ α) :
    Defined B Γ (fun τ => WordAt (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (Defined.arithmetic s (b₀.ordinal))
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem d₀))
    (Defined.and (le_def s d₀ r₀)
    (Defined.and (le_def s r₀ e₀)
    (le_def s e₀ b₀)))))

#print axioms wordAt_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
