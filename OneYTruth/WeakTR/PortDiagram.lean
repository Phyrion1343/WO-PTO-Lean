import OneYTruth.WeakTR.PortTree

/-! Definability of the translated bottom edges and of all decorations. -/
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

noncomputable def Diagram (d p f l : Obj A) := pair d (pair p (pair f l))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem diagram_inj (r : Diagram d p₀ f t = Diagram d' p₁ f' t₁) :
    d = d' ∧ p₀ = p₁ ∧ f = f' ∧ t = t₁ := by
  obtain ⟨u,v⟩ := pair_split r
  obtain ⟨w,y⟩ := pair_split v
  exact ⟨u,w,pair_split y⟩

def Edges (p g x u p' : Obj A) := Encodes (Bottom (lookup p) g x u) p'
def Labels (l g e l' : Obj A) := Exact (DataAt l g) e l'

theorem bottom_def (p₀ : Shown B Γ p) (g₀ : Shown B Γ q) (x₀ : Shown B Γ l) (u₀ : Shown B Γ α) (v₀ : Shown B Γ β) (w₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Bottom (lookup (p τ)) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry ((h1.comp (m2.ground B)).pair h2) (v₀.comp ((m1.trans m2).ground B))))
      (Defined.or (Defined.and (Defined.or (Defined.arithmetic s ((h1.comp (m2.ground B)).eq (Expr.const _ (zero A))))
            ((Defined.arithmetic s (h2.eq (x₀.comp ((m1.trans m2).ground B))))).neg)
          (by
            refine exObj s ?_
            intro X3 C3 π3 m3 v3 h3
            exact (Defined.and (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
              (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((h1.comp ((m2.trans m3).ground B)).pair h3) (w₀.comp ((m1.trans (m2.trans m3)).ground B)))))))
        (Defined.and (Defined.arithmetic s (h2.eq (x₀.comp ((m1.trans m2).ground B))))
          (by
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            refine exObj s ?_
            intro X5 C5 π5 m5 v5 h5
            exact (Defined.and (Register.later_def s (h4.comp (m5.ground B)) (h1.comp ((m2.trans (m4.trans m5)).ground B)))
              (Defined.and (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans (m4.trans m5))).ground B)).entry (u₀.comp ((m1.trans (m2.trans (m4.trans m5))).ground B)) h5))
              (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans (m4.trans m5))).ground B)).entry ((h4.comp (m5.ground B)).pair h5) (w₀.comp ((m1.trans (m2.trans (m4.trans m5))).ground B)))))))))))

theorem edges_def (p₀ : Shown B Γ p) (g₀ : Shown B Γ q) (x₀ : Shown B Γ l) (u₀ : Shown B Γ α) (r₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Edges (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (bottom_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)))))

theorem labels_def (l₀ : Shown B Γ p) (g₀ : Shown B Γ q) (e₀ : Shown B Γ l) (r₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Labels (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (e₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (dataAt_low s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))


#print axioms edges_def
#print axioms labels_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
