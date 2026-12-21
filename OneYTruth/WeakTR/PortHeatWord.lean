import OneYTruth.WeakTR.PortConeLinks

/-! A true hot copy is determined by its internal interval and the ordinal offset of its tile. -/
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


def HeatWord (c h k f z : Obj A) :=
  ∃ d u g t a b w, Word (zero A) d f ∧ Plus c k u ∧
    HeatingTest c d u g t a b w ∧ Transport (Raise c g t) (Image h k) f z

theorem hotSeam_def (c₀ : Shown B Γ p) (h₀ : Shown B Γ q) (x₀ : Shown B Γ l) (k₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => HotSeam (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Register.later_def s (h1.comp ((m2.trans m3).ground B)) (k₀.comp ((m1.trans (m2.trans m3)).ground B)))
      (Defined.and (im_low s (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
      (Defined.and (plus_low s (c₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) h3)
      (by
        refine allObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.iff (Defined.arithmetic s (h4.mem (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
          (Defined.arithmetic s (h4.eq ((Expr.const _ (zero A)).pair ((h3.comp (m4.ground B)).pair ((Expr.const _ (tag₀ A)).pair (h2.comp ((m3.trans m4).ground B)))))))))))))

theorem raise_def (c₀ : Shown B Γ p) (g₀ : Shown B Γ q) (t₀ : Shown B Γ l) (x₀ : Shown B Γ α) (y₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Raise (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (x₀.mem c₀))
      (Defined.arithmetic s (x₀.eq y₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (Defined.arithmetic s ((g₀.comp (m1.ground B)).entry (x₀.comp (m1.ground B)) h1))
        (Defined.arithmetic s ((t₀.comp (m1.ground B)).entry ((Expr.const _ (tag₁ A)).pair h1) (y₀.comp (m1.ground B)))))))

theorem mapHot_def (c₀ : Shown B Γ p) (g₀ : Shown B Γ q) (t₀ : Shown B Γ l) (h₀ : Shown B Γ α) (k₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (v₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => MapPart (Raise (p τ) (q τ) (l τ)) (Image (α τ) (β τ)) (γ τ) (δ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    exact (Defined.and (Defined.arithmetic s ((u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).pair (h3.comp ((m4.trans (m5.trans m6)).ground B))))))
      (Defined.and (Defined.arithmetic s ((v₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h4.comp ((m5.trans m6).ground B)).pair ((h5.comp (m6.ground B)).pair h6))))
      (Defined.and (raise_def s (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (g₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h4.comp ((m5.trans m6).ground B)))
      (Defined.and (raise_def s (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (g₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (h5.comp (m6.ground B)))
      (switch_low s (h₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (k₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) h6))))))

theorem transportHot_def (c₀ : Shown B Γ p) (g₀ : Shown B Γ q) (t₀ : Shown B Γ l) (h₀ : Shown B Γ α) (k₀ : Shown B Γ β) (f₀ : Shown B Γ γ) (w₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Transport (Raise (p τ) (q τ) (l τ)) (Image (α τ) (β τ)) (γ τ) (δ τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (w₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        exact (Defined.and (Defined.arithmetic s (h2.mem (f₀.comp ((m1.trans m2).ground B))))
          (mapHot_def s (c₀.comp ((m1.trans m2).ground B)) (g₀.comp ((m1.trans m2).ground B)) (t₀.comp ((m1.trans m2).ground B)) (h₀.comp ((m1.trans m2).ground B)) (k₀.comp ((m1.trans m2).ground B)) h2 (h1.comp (m2.ground B)))))))

theorem heatWord_def (c₀ : Shown B Γ p) (h₀ : Shown B Γ q) (k₀ : Shown B Γ l) (f₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => HeatWord (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    refine exObj s ?_
    intro X7 C7 π7 m7 v7 h7
    exact (Defined.and (word_low s (Expr.const _ (zero A)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7))))).ground B)) (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)))
      (Defined.and (plus_low s (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (k₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)))
      (Defined.and (heating_test_low s (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h5.comp ((m6.trans m7).ground B)) (h6.comp (m7.ground B)) h7)
      (transportHot_def s (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (k₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)))))))

#print axioms heatWord_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
