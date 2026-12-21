import OneYTruth.WeakTR.PortMirrorPaid

/-! Definability of retained old names and the word comparison in §3.2. -/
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

theorem old_segment_low (b₀ : Shown B Γ p) (w₀ : Shown B Γ q) (r₀ : Shown B Γ l) (m₀ : Shown B Γ α) (k₀ : Shown B Γ β) :
    Defined B Γ (fun τ => OldSegment (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (Defined.arithmetic s (r₀.ordinal))
    (Defined.and (le_def s r₀ b₀)
    (Defined.and (le_def s k₀ b₀)
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem m₀))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (span_def s (m₀.comp (m1.ground B)) (k₀.comp (m1.ground B)) h1)
        (by
          refine allObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (Defined.iff (pos_def s (w₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
            (Defined.or (Defined.and (le_def s (h1.comp (m2.ground B)) (r₀.comp ((m1.trans m2).ground B)))
                (Defined.arithmetic s (h2.eq ((Expr.const _ (zero A)).pair (Expr.const _ (zero A))))))
              (Defined.and (Defined.arithmetic s ((r₀.comp ((m1.trans m2).ground B)).mem (h1.comp (m2.ground B))))
                (Defined.arithmetic s (h2.eq (Expr.const _ (star A))))))))))
    (Defined.and (by
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (address_def s (w₀.comp (m3.ground B)) (m₀.comp (m3.ground B)) h3))
    (Defined.or (Defined.arithmetic s (m₀.eq (Expr.const _ (tag₁ A))))
      ((address_def s w₀ m₀ (Expr.const _ (zero A)))).neg)))))))

theorem reflect_piece_low (h₀ : Shown B Γ p) (t₀ : Shown B Γ q) (b₀ : Shown B Γ l) (w₀ : Shown B Γ α) (m₀ : Shown B Γ β) (k₀ : Shown B Γ γ) (x₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => ReflectPiece (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.or (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans m2).ground B)).eq ((Expr.const _ (zero A)).pair (h1.comp (m2.ground B)))))
        (Defined.and (Defined.arithmetic s ((h₀.comp ((m1.trans m2).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp (m2.ground B))) h2))
        (by
          refine allObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (Defined.imp (span_def s (m₀.comp ((m1.trans (m2.trans m3)).ground B)) (k₀.comp ((m1.trans (m2.trans m3)).ground B)) h3)
            (address_def s (w₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (h2.comp (m3.ground B))))))))
    (Defined.or (by
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine exObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m4.trans m5).ground B)).eq ((Expr.const _ (tag₁ A)).pair ((h4.comp (m5.ground B)).pair h5))))
        (Defined.arithmetic s (((m₀.comp ((m4.trans m5).ground B)).pair ((k₀.comp ((m4.trans m5).ground B)).pair (x₀.comp ((m4.trans m5).ground B)))).mem (w₀.comp ((m4.trans m5).ground B))))))
    (Defined.or (Defined.and (Defined.arithmetic s (x₀.eq (Expr.const _ (formal A))))
      (Defined.and (Defined.arithmetic s (m₀.eq (Expr.const _ (zero A))))
      (Defined.and (Defined.arithmetic s (k₀.eq (Expr.const _ (tag₁ A))))
      (address_def s w₀ (Expr.const _ (tag₁ A)) (Expr.const _ (zero A))))))
    (by
      refine exObj s ?_
      intro X6 C6 π6 m6 v6 h6
      exact (Defined.and (Defined.arithmetic s ((x₀.comp (m6.ground B)).eq ((Expr.const _ (tag₁ A)).pair ((t₀.comp (m6.ground B)).pair h6))))
        (old_segment_low s (b₀.comp (m6.ground B)) (w₀.comp (m6.ground B)) h6 (m₀.comp (m6.ground B)) (k₀.comp (m6.ground B))))))))

theorem reflects_low (h₀ : Shown B Γ p) (t₀ : Shown B Γ q) (b₀ : Shown B Γ l) (f₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Reflects (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (Defined.arithmetic s (((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)).mem (f₀.comp ((m1.trans (m2.trans m3)).ground B))))
      (reflect_piece_low s (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (t₀.comp ((m1.trans (m2.trans m3)).ground B)) (b₀.comp ((m1.trans (m2.trans m3)).ground B)) (w₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3)))

#print axioms reflects_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
