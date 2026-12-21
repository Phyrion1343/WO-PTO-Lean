import OneYTruth.WeakTR.PortKindsLow

/-! Internal formulas for the exact chip path and t restrictions. -/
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

theorem viaF_def (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (i₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ViaF (lookup (p τ)) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (Defined.arithmetic s (p₀.entry i₀ y₀))
    (kind_def s l₀ y₀ (Expr.const _ (normal A))))

theorem viaG_def (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (i₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ViaG (lookup (p τ)) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((p₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
      (Defined.and (kind_def s (l₀.comp (m1.ground B)) h1 (Expr.const _ (chipF A)))
      (viaF_def s (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (y₀.comp (m1.ground B))))))

theorem viaT_def (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (i₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ViaT (lookup (p τ)) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((p₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
      (Defined.and (kind_def s (l₀.comp (m1.ground B)) h1 (Expr.const _ (chipG A)))
      (viaG_def s (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (y₀.comp (m1.ground B))))))

theorem belongs_def (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (i₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Belongs (lookup (p τ)) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (Defined.and (kind_def s l₀ i₀ (Expr.const _ (chipF A)))
      (viaF_def s p₀ l₀ i₀ y₀))
    (Defined.and (kind_def s l₀ i₀ (Expr.const _ (chipG A)))
      (viaG_def s p₀ l₀ i₀ y₀)))

theorem owned_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (y₀ : Shown B Γ l) (c₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Owned (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.iff (link_def s (f₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (i₀.comp ((m1.trans m2).ground B)) h2)
      (Defined.and (span_def s (Expr.const _ (zero A)) (c₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
        (Defined.arithmetic s (h2.eq (y₀.comp ((m1.trans m2).ground B)))))))

theorem packet_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Packet (lookup (p τ)) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (belongs_def s (p₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
      (Defined.and (heightAt_def s (f₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (Defined.and (sizeAt_def s (f₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) h2)
      (owned_def s (f₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)))))

theorem leaf_def (p₀ : Shown B Γ p) (d₀ : Shown B Γ q) (i₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Leaf (lookup (p τ)) (q τ) (l τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
      ((Defined.arithmetic s ((p₀.comp (m1.ground B)).entry h1 (i₀.comp (m1.ground B))))).neg))

theorem exit_def (p₀ : Shown B Γ p) (d₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (i₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Exit (lookup (p τ)) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (kind_def s l₀ i₀ (Expr.const _ (exitT A)))
    (Defined.and (markAt_def s l₀ i₀ (Expr.const _ (zero A)))
    (Defined.and (leaf_def s p₀ d₀ i₀)
    (Defined.and (sizeAt_def s f₀ i₀ (Expr.const _ (tag₁ A)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (viaT_def s (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)
        (owned_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1 (Expr.const _ (tag₁ A)))))))))

theorem point_def (p₀ : Shown B Γ p) (d₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (i₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Point (lookup (p τ)) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (kind_def s l₀ i₀ (Expr.const _ (normal A)))
      (by
        refine exObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (Defined.and (sizeAt_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)
          (Defined.arithmetic s ((Expr.const _ (zero A)).mem h1)))))
    (Defined.or (Defined.and (kind_def s l₀ i₀ (Expr.const _ (solid A)))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        exact (Defined.and (sizeAt_def s (f₀.comp (m2.ground B)) (i₀.comp (m2.ground B)) h2)
          (Defined.arithmetic s ((Expr.const _ (tag₁ A)).mem h2)))))
    (Defined.or (packet_def s p₀ f₀ l₀ i₀)
    (exit_def s p₀ d₀ f₀ l₀ i₀))))

#print axioms point_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
