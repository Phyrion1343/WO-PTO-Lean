import OneYTruth.WeakTR.PortFrameCopy

/-! Low formulas for the point data and their capacities. -/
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

theorem kind_def (l₀ : Shown B Γ p) (i₀ : Shown B Γ q) (k₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Kind (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.arithmetic s ((l₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) ((k₀.comp (m1.ground B)).pair h1))))

theorem markAt_def (l₀ : Shown B Γ p) (i₀ : Shown B Γ q) (m₀ : Shown B Γ l) :
    Defined B Γ (fun τ => MarkAt (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.arithmetic s ((l₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) (h1.pair (m₀.comp (m1.ground B))))))

theorem sizeAt_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (c₀ : Shown B Γ l) :
    Defined B Γ (fun τ => SizeAt (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((f₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
      (word_low s (Expr.const _ (zero A)) (c₀.comp (m1.ground B)) h1)))

theorem heightAt_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (c₀ : Shown B Γ l) :
    Defined B Γ (fun τ => HeightAt (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.arithmetic s (c₀.ordinal))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (sizeAt_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)
        (Register.later_def s h1 (c₀.comp (m1.ground B))))))

theorem ordinary_def (l₀ : Shown B Γ p) (i₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Ordinary (p τ) (q τ)) := by
  exact (Defined.or (kind_def s l₀ i₀ (Expr.const _ (normal A)))
    (kind_def s l₀ i₀ (Expr.const _ (solid A))))

theorem chip_def (l₀ : Shown B Γ p) (i₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Chip (p τ) (q τ)) := by
  exact (Defined.or (kind_def s l₀ i₀ (Expr.const _ (chipF A)))
    (kind_def s l₀ i₀ (Expr.const _ (chipG A))))

theorem capacity_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (i₀ : Shown B Γ l) (c₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Capacity (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (Defined.and (kind_def s l₀ i₀ (Expr.const _ (normal A)))
      (heightAt_def s f₀ i₀ c₀))
    (Defined.and (kind_def s l₀ i₀ (Expr.const _ (solid A)))
      (sizeAt_def s f₀ i₀ c₀)))

theorem within_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Within (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (link_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
      (by
        refine exObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.and (capacity_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) h4)
          (le_def s (h3.comp (m4.ground B)) h4)))))

#print axioms within_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
