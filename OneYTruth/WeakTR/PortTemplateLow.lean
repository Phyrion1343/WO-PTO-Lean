import OneYTruth.WeakTR.PortWindow

/-! The arity e is an absolute endpoint. A template is checked in a single step. -/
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

theorem uniform_def (a₀ : Shown B Γ p) (b₀ : Shown B Γ q) (x₀ : Shown B Γ l) (f₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Uniform (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (word_low s a₀ b₀ f₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (span_def s (a₀.comp (m1.ground B)) (b₀.comp (m1.ground B)) h1)
        (part_def s (f₀.comp (m1.ground B)) h1 (a₀.comp (m1.ground B)) (b₀.comp (m1.ground B)) (x₀.comp (m1.ground B))))))

theorem allReal_def (f₀ : Shown B Γ p) :
    Defined B Γ (fun τ => AllReal (p τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (pos_def s (f₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (by
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.arithmetic s ((h2.comp (m3.ground B)).eq ((Expr.const _ (tag₀ A)).pair h3))))))

theorem privateTail_def (d₀ : Shown B Γ p) (f₀ : Shown B Γ q) :
    Defined B Γ (fun τ => PrivateTail (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (word_low s (d₀.comp (m1.ground B)) h1 (f₀.comp (m1.ground B)))
      (by
        refine allObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.imp (pos_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)
          (by
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            refine exObj s ?_
            intro X5 C5 π5 m5 v5 h5
            exact (Defined.arithmetic s ((h3.comp ((m4.trans m5).ground B)).eq ((Expr.const _ (tag₁ A)).pair ((h4.comp (m5.ground B)).pair h5)))))))))

theorem front_def (r₀ : Shown B Γ p) (f₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Front (p τ) (q τ)) := by
  exact (Defined.and (word_low s (Expr.const _ (zero A)) r₀ f₀)
    (allReal_def s f₀))

theorem plain_def (w₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Plain (p τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem (h1.comp ((m2.trans m3).ground B))))
      (Defined.and (front_def s (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
      (Defined.and (privateTail_def s (h1.comp ((m2.trans m3).ground B)) h3)
      (join_def s (h2.comp (m3.ground B)) h3 (w₀.comp ((m1.trans (m2.trans m3)).ground B)))))))

theorem window_def (e₀ : Shown B Γ p) (w₀ : Shown B Γ q) (r₀ : Shown B Γ l) (f₀ : Shown B Γ α) (g₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Window (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (Defined.arithmetic s (r₀.mem e₀))
    (Defined.and (front_def s r₀ f₀)
    (Defined.and (privateTail_def s e₀ g₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (uniform_def s (Expr.const _ (zero A)) (e₀.comp (m1.ground B)) (Expr.const _ (formal A)) h1)
        (plug_def s (f₀.comp (m1.ground B)) (g₀.comp (m1.ground B)) h1 (r₀.comp (m1.ground B)) (e₀.comp (m1.ground B)) (w₀.comp (m1.ground B))))))))

theorem templateWord_def (e₀ : Shown B Γ p) (w₀ : Shown B Γ q) :
    Defined B Γ (fun τ => TemplateWord (p τ) (q τ)) := by
  exact (Defined.or (plain_def s w₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (window_def s (e₀.comp ((m1.trans (m2.trans m3)).ground B)) (w₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3)))

theorem rootAt_def (p₀ : Shown B Γ p) (i₀ : Shown B Γ q) :
    Defined B Γ (fun τ => RootAt (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact ((Defined.arithmetic s ((p₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))).neg)

theorem openRoot_def (e₀ : Shown B Γ p) (w₀ : Shown B Γ q) :
    Defined B Γ (fun τ => OpenRoot (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (window_def s (e₀.comp ((m1.trans m2).ground B)) (w₀.comp ((m1.trans m2).ground B)) (Expr.const _ (zero A)) (h1.comp (m2.ground B)) h2))

theorem ordMarks_def (d₀ : Shown B Γ p) (l₀ : Shown B Γ q) :
    Defined B Γ (fun τ => OrdMarks (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
      (Defined.imp (markAt_def s (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (Defined.arithmetic s (h2.ordinal)))))


theorem template_def (e₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Template (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (Defined.arithmetic s (e₀.ordinal))
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem e₀))
    (Defined.and (frame_low s d₀ p₀ f₀ l₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (Defined.and (templateWord_def s (e₀.comp ((m1.trans m2).ground B)) h2)
          (Defined.and (Defined.imp (rootAt_def s (p₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
            (openRoot_def s (e₀.comp ((m1.trans m2).ground B)) h2))
          (ordMarks_def s (d₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B))))))))))


#print axioms template_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
