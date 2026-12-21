import OneYTruth.WeakTR.PortRaiseUnique

/-! Heat the strict cone and the chips of its owners. Exits are never heated. -/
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


def Warm (f l c x i : Obj A) :=
  Interior f l c x i ∨ (Chip l i ∧ Trace (Link f c) i x)

def HotColumn (f l c h x k i z : Obj A) :=
  (k = zero A ∧ lookup f i z) ∨
  (mem (zero A) k ∧
    ((i = x ∧ HotSeam c h x k z) ∨
     (i ≠ x ∧ ∃ w, lookup f i w ∧
       ((Warm f l c x i ∧ HeatWord c h k w z) ∨
        (¬Warm f l c x i ∧ Transport Eq (Image h k) w z)))))

def HotValue (f l c g h x v z : Obj A) :=
  ∃ k i, lookup g (pair k i) v ∧ HotColumn f l c h x k i z

def HotWords (f l c g h x e w : Obj A) := Exact (HotValue f l c g h x) e w

theorem warm_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (x₀ : Shown B Γ α) (i₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Warm (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (strictCone_def s f₀ l₀ c₀ x₀ i₀)
    (Defined.and (chip_def s l₀ i₀)
      (trace_link_def s f₀ c₀ i₀ x₀)))

theorem hotColumn_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (h₀ : Shown B Γ α) (x₀ : Shown B Γ β) (k₀ : Shown B Γ γ) (i₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => HotColumn (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (k₀.eq (Expr.const _ (zero A))))
      (Defined.arithmetic s (f₀.entry i₀ z₀)))
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem k₀))
      (Defined.or (Defined.and (Defined.arithmetic s (i₀.eq x₀))
          (hotSeam_def s c₀ h₀ x₀ k₀ z₀))
        (Defined.and ((Defined.arithmetic s (i₀.eq x₀))).neg
          (by
            refine exObj s ?_
            intro X1 C1 π1 m1 v1 h1
            exact (Defined.and (Defined.arithmetic s ((f₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
              (Defined.or (Defined.and (warm_def s (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (c₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) (i₀.comp (m1.ground B)))
                  (heatWord_def s (c₀.comp (m1.ground B)) (h₀.comp (m1.ground B)) (k₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B))))
                (Defined.and ((warm_def s (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (c₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) (i₀.comp (m1.ground B)))).neg
                  (shift_low s (h₀.comp (m1.ground B)) (k₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)))))))))))

theorem hotValue_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (g₀ : Shown B Γ α) (h₀ : Shown B Γ β) (x₀ : Shown B Γ γ) (v₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => HotValue (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry ((h1.comp (m2.ground B)).pair h2) (v₀.comp ((m1.trans m2).ground B))))
      (hotColumn_def s (f₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (c₀.comp ((m1.trans m2).ground B)) (h₀.comp ((m1.trans m2).ground B)) (x₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (z₀.comp ((m1.trans m2).ground B)))))

theorem hotWords_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (g₀ : Shown B Γ α) (h₀ : Shown B Γ β) (x₀ : Shown B Γ γ) (e₀ : Shown B Γ δ) (w₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => HotWords (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (w₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (e₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (hotValue_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (c₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))


theorem hotValue_rel (f l c g h x : Obj A) : WRel (HotValue f l c g h x) :=
  fun i j => hotValue_def s (.const _ _) (.const _ _) (.const _ _)
    (.const _ _) (.const _ _) (.const _ _) i j

#print axioms hotWords_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
