import OneYTruth.WeakTR.PortPointsLow

/-! Internal closure tests for (1) and bottom ancestry. -/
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

theorem trace_parent_def (p₀ : Shown B Γ p) (x₀ : Shown B Γ q) (y₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Trace (lookup (p τ)) (q τ) (l τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s ((x₀.comp (m1.ground B)).mem h1))
      (Defined.imp (by
        refine allObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.imp (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (h1.comp ((m2.trans m3).ground B))))
          (Defined.imp (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
          (Defined.arithmetic s (h3.mem (h1.comp ((m2.trans m3).ground B)))))))
      (Defined.arithmetic s ((y₀.comp (m1.ground B)).mem h1)))))

theorem trace_link_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (x₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Trace (Link (p τ) (q τ)) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s ((x₀.comp (m1.ground B)).mem h1))
      (Defined.imp (by
        refine allObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.imp (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (h1.comp ((m2.trans m3).ground B))))
          (Defined.imp (link_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)
          (Defined.arithmetic s (h3.mem (h1.comp ((m2.trans m3).ground B)))))))
      (Defined.arithmetic s ((y₀.comp (m1.ground B)).mem h1)))))

theorem meets_def (f₀ : Shown B Γ p) (j₀ : Shown B Γ q) (x₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Meets (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s ((Expr.const _ (zero A)).mem h1))
      (Defined.imp (Defined.arithmetic s (h1.mem (j₀.comp (m1.ground B))))
      (trace_link_def s (f₀.comp (m1.ground B)) h1 (x₀.comp (m1.ground B)) (y₀.comp (m1.ground B))))))

theorem chains_def (f₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Chains (p τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (link_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
      (meets_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))))

theorem path_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Ancestral (lookup (p τ)) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (link_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
      (trace_parent_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))))

theorem earlier_def (f₀ : Shown B Γ p) (d₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Earlier (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (link_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
      (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).mem (d₀.comp ((m1.trans (m2.trans m3)).ground B))))
        (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (h1.comp ((m2.trans m3).ground B)))))))

theorem single_def (f₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Single (lookup (p τ))) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))
      (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) h3))
      (Defined.arithmetic s ((h2.comp (m3.ground B)).eq h3)))))

theorem haswords_def (f₀ : Shown B Γ p) (d₀ : Shown B Γ q) :
    Defined B Γ (fun τ => HasWords (p τ) (q τ)) := by
  exact (Defined.and (single_def s f₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
          (by
            refine exObj s ?_
            intro X3 C3 π3 m3 v3 h3
            exact (word_low s (Expr.const _ (zero A)) h3 (h2.comp (m3.ground B))))))))

theorem rooted_def (p₀ : Shown B Γ p) (d₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Rooted (lookup (p τ)) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
      (Defined.imp ((Defined.arithmetic s (h1.eq (Expr.const _ (zero A))))).neg
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        exact (Defined.arithmetic s ((p₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))))))

#print axioms rooted_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
