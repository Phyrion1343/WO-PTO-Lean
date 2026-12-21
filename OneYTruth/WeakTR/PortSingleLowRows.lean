import OneYTruth.WeakTR.PortSingleTurnAll

/-! The shifted-row convention is expressible without quantifying over external maps. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
theorem level_def (i₀ : Shown B Γ p) (j₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Level (p τ) (q τ)) := by
  exact (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem i₀))
    (Defined.or (Register.later_def s i₀ j₀)
      (Defined.and (Defined.arithmetic s (i₀.eq (Expr.const _ (tag₁ A))))
        (Defined.arithmetic s (j₀.eq (Expr.const _ (tag₁ A)))))))

open Local.Diagram.Static.Rows
theorem real_row_def (M : ℕ) (nK : Known B Γ n) (g₀ : Shown B Γ p) (x₀ : Shown B Γ q)
    (a₀ : Shown B Γ l) (r₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => RealRow (lookup (p τ)) M (n τ) (q τ) (l τ) (α τ) (β τ)) := by
  refine ((Defined.arithmetic s (z₀.eq (.const _ (head A)))).and
    ((Defined.arithmetic s (a₀.eq (.const _ (tag₁ A)))).and
    ((Defined.arithmetic s (r₀.eq (.const _ (tag₁ A)))).and
    (Defined.arithmetic s (x₀.eq (.const _ (slot A 3))))))).or ?_
  refine exObj s ?_
  intro X1 C1 π1 m1 v1 h1
  refine exObj s ?_
  intro X2 C2 π2 m2 v2 h2
  refine exObj s ?_
  intro X3 C3 π3 m3 v3 h3
  have p := (m1.trans (m2.trans m3))
  have h := p.ground B
  have i := h1.comp ((m2.trans m3).ground B)
  have j := h2.comp (m3.ground B)
  exact (Defined.arithmetic s ((z₀.comp h).eq ((Expr.const _ (tag₀ A)).pair i))).and
    ((Defined.arithmetic s ((g₀.comp h).entry i j)).and
    ((level_def s h3 (r₀.comp h)).and (leg_def s M (nK.comp p) h3 (x₀.comp h) j)))

theorem column_def (M : ℕ) (nK : Known B Γ n) (g₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (x₀ : Shown B Γ β) :
    Defined B Γ (fun τ => ReadColumn ht₀ M (n τ) (lookup (p τ)) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B))))
      (Defined.and (word_low s (Expr.const _ (zero A)) (h2.comp (m3.ground B)) (h1.comp ((m2.trans m3).ground B)))
      (Defined.and (stats_def s ht₀ M (nK.comp (m1.trans (m2.trans m3))) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)
      (Defined.and (Defined.or (Defined.and (Defined.or (kind_def s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (Expr.const _ (normal A)))
            (kind_def s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (Expr.const _ (exitT A))))
          (Defined.arithmetic s (h3.eq (Expr.const _ (tag₁ A)))))
        (Defined.and (chip_def s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)))
          (Defined.arithmetic s (h3.eq (Expr.const _ (slot A 2))))))
      (by
        refine allObj s ?_
        intro X5 C5 π5 m5 v5 h5
        refine allObj s ?_
        intro X6 C6 π6 m6 v6 h6
        exact (Defined.imp (pos_def s (h1.comp ((m2.trans (m3.trans (m5.trans m6))).ground B)) (h5.comp (m6.ground B)) h6)
          (real_row_def s M (nK.comp (m1.trans (m2.trans (m3.trans (m5.trans m6))))) (g₀.comp ((m1.trans (m2.trans (m3.trans (m5.trans m6)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m5.trans m6)))).ground B)) (h2.comp ((m3.trans (m5.trans m6)).ground B)) (h5.comp (m6.ground B)) h6))))))))

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
