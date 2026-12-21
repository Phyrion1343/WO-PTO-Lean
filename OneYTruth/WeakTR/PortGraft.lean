import OneYTruth.WeakTR.PortOffset

/-! The bottom roots are attached to the old payer's parent. No other edges leave the forest. -/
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


def Graft (p q u g v w : Obj A) :=
  (mem v u ∧ lookup p v w) ∨ ∃ i, Offset g i v ∧
    ((RootAt q i ∧ lookup p u w) ∨ ∃ j, lookup q i j ∧ Offset g j w)

def CarryData (l b u g v z : Obj A) :=
  (mem v u ∧ lookup l v z) ∨ ∃ i, Offset g i v ∧ lookup b i z

def CarryWord (f b u g a h v z : Obj A) :=
  (mem v u ∧ lookup f v z) ∨ ∃ i w, Offset g i v ∧ lookup b i w ∧ Bind (Offset g) a w h z

theorem bind_def (a₀ : Shown B Γ p) (w₀ : Shown B Γ q) (h₀ : Shown B Γ l) (g₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Bind (Offset (α τ)) (p τ) (q τ) (l τ) (β τ)) := by
  exact (Defined.or (Defined.and (plain_def s w₀)
      (shift_low s g₀ (Expr.const _ (tag₁ A)) w₀ z₀))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.and (window_def s (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)))
        (Defined.and (shift_low s (g₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (Expr.const _ (tag₁ A)) (h2.comp ((m3.trans m4).ground B)) h4)
        (plug_def s h4 (h3.comp (m4.ground B)) (h₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))

omit [Nonempty N] [Nonempty R] in
theorem into_def (g₀ : Shown B Γ p) (i₀ : Shown B Γ q) (v₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Offset (p τ) (q τ) (l τ)) := by
  exact (im_low s g₀ (Expr.const _ (tag₁ A)) i₀ v₀)

theorem graft_def (p₀ : Shown B Γ p) (q₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (v₀ : Shown B Γ β) (w₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Graft (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (v₀.mem u₀))
      (Defined.arithmetic s (p₀.entry v₀ w₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (into_def s (g₀.comp (m1.ground B)) h1 (v₀.comp (m1.ground B)))
        (Defined.or (Defined.and (rootAt_def s (q₀.comp (m1.ground B)) h1)
            (Defined.arithmetic s ((p₀.comp (m1.ground B)).entry (u₀.comp (m1.ground B)) (w₀.comp (m1.ground B)))))
          (by
            refine exObj s ?_
            intro X2 C2 π2 m2 v2 h2
            exact (Defined.and (Defined.arithmetic s ((q₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
              (into_def s (g₀.comp ((m1.trans m2).ground B)) h2 (w₀.comp ((m1.trans m2).ground B)))))))))

theorem carryData_def (l₀ : Shown B Γ p) (b₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (v₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => CarryData (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (v₀.mem u₀))
      (Defined.arithmetic s (l₀.entry v₀ z₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (into_def s (g₀.comp (m1.ground B)) h1 (v₀.comp (m1.ground B)))
        (Defined.arithmetic s ((b₀.comp (m1.ground B)).entry h1 (z₀.comp (m1.ground B)))))))

theorem carryWord_def (f₀ : Shown B Γ p) (b₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (a₀ : Shown B Γ β) (h₀ : Shown B Γ γ) (v₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => CarryWord (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (v₀.mem u₀))
      (Defined.arithmetic s (f₀.entry v₀ z₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (into_def s (g₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (v₀.comp ((m1.trans m2).ground B)))
        (Defined.and (Defined.arithmetic s ((b₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (bind_def s (a₀.comp ((m1.trans m2).ground B)) h2 (h₀.comp ((m1.trans m2).ground B)) (g₀.comp ((m1.trans m2).ground B)) (z₀.comp ((m1.trans m2).ground B)))))))

#print axioms carryWord_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
