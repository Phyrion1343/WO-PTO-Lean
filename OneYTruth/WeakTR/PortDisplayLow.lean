import OneYTruth.WeakTR.PortExposeDisplay

/-! Internal formulas for the visible domain, real edges and stretched sizes. -/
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
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


def Sees (n : ℕ) (r reds e q t d p f l : Obj A) :=
  Spine (Image r (zero A)) e q d p ∧
  (∀ v, (∃ i, Image r (zero A) i v) ↔ mem v d ∧ ¬Dormant n d p f l reds v) ∧
  ∀ i v m, Image r (zero A) i v → MarkAt l v m → MarkAt t i m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem sees_iff :
    Sees k₀ r reds e p₁ l₁ d p₀ f l₀ ↔ Audience k₀ (Image r (zero A)) reds e p₁ l₁ d p₀ f l₀ :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2 _ _ _⟩,fun h => ⟨h.spine,h.showAt,fun _ _ _ => h.label⟩⟩

theorem sees_low (n : ℕ) (r₀ : Shown B Γ p) (a₀ : Shown B Γ q) (e₀ : Shown B Γ l) (q₀ : Shown B Γ α) (t₀ : Shown B Γ β) (d₀ : Shown B Γ γ) (c₀ : Shown B Γ δ) (f₀ : Shown B Γ ε) (l₀ : Shown B Γ ζ) :
    Defined B Γ (fun τ => Sees n (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ)) := by
  exact (Defined.and (spine_low s r₀ e₀ q₀ d₀ c₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.iff (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (im_low s (r₀.comp ((m1.trans m2).ground B)) (Expr.const _ (zero A)) h2 (h1.comp (m2.ground B))))
        (Defined.and (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
          ((dormant_low s n (d₀.comp (m1.ground B)) (c₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (a₀.comp (m1.ground B)) h1)).neg)))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (im_low s (r₀.comp ((m3.trans (m4.trans m5)).ground B)) (Expr.const _ (zero A)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)))
        (Defined.imp (markAt_def s (l₀.comp ((m3.trans (m4.trans m5)).ground B)) (h4.comp (m5.ground B)) h5)
        (markAt_def s (t₀.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) h5))))))

theorem rowPosition_low (b₀ : Shown B Γ p) (a₀ : Shown B Γ q) (t₀ : Shown B Γ l) (y₀ : Shown B Γ α) (i₀ : Shown B Γ β) (j₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Position (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (y₀.mem a₀))
      (fiber_low s b₀ t₀ y₀ i₀ j₀))
    (Defined.and ((Defined.arithmetic s (y₀.mem a₀))).neg
      (Defined.arithmetic s (j₀.eq i₀))))

theorem rowLinks_low (r₀ : Shown B Γ p) (b₀ : Shown B Γ q) (a₀ : Shown B Γ l) (t₀ : Shown B Γ α) (f₀ : Shown B Γ β) (l₀ : Shown B Γ γ) (w₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => RowLinks (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine allObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.imp (im_low s (r₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (Expr.const _ (zero A)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)))
      (Defined.imp (ordinary_def s (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)))
      (Defined.iff (link_def s (w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h3.comp (m4.ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4)
        (by
          refine exObj s ?_
          intro X5 C5 π5 m5 v5 h5
          refine exObj s ?_
          intro X6 C6 π6 m6 v6 h6
          exact (Defined.and (link_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h5.comp (m6.ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) h6)
            (Defined.and (rowPosition_low s (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (h5.comp (m6.ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)))
            (im_low s (r₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (Expr.const _ (zero A)) (h4.comp ((m5.trans m6).ground B)) h6))))))))

theorem rowSizes_low (r₀ : Shown B Γ p) (b₀ : Shown B Γ q) (z₀ : Shown B Γ l) (a₀ : Shown B Γ α) (h₀ : Shown B Γ β) (t₀ : Shown B Γ γ) (f₀ : Shown B Γ δ) (l₀ : Shown B Γ ε) (w₀ : Shown B Γ ζ) (u₀ : Shown B Γ η) :
    Defined B Γ (fun τ => RowSizes (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (im_low s (r₀.comp ((m1.trans m2).ground B)) (Expr.const _ (zero A)) (h1.comp (m2.ground B)) h2)
      (Defined.imp (ordinary_def s (l₀.comp ((m1.trans m2).ground B)) h2)
      (Defined.and (Defined.imp (Defined.arithmetic s (h2.mem (h₀.comp ((m1.trans m2).ground B))))
          (Defined.and (kind_def s (u₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (Expr.const _ (solid A)))
            (sizeAt_def s (w₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (z₀.comp ((m1.trans m2).ground B)))))
        (Defined.and (Defined.imp (Defined.and (Defined.arithmetic s (h2.mem (a₀.comp ((m1.trans m2).ground B))))
            ((Defined.arithmetic s (h2.mem (h₀.comp ((m1.trans m2).ground B))))).neg)
          (Defined.and (kind_def s (u₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (Expr.const _ (normal A)))
            (by
              refine allObj s ?_
              intro X3 C3 π3 m3 v3 h3
              refine allObj s ?_
              intro X4 C4 π4 m4 v4 h4
              exact (Defined.imp (sizeAt_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)))
                (Defined.imp (coord_low s (b₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
                (sizeAt_def s (w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4))))))
        (Defined.imp ((Defined.arithmetic s (h2.mem (a₀.comp ((m1.trans m2).ground B))))).neg
          (Defined.and (by
              refine allObj s ?_
              intro X5 C5 π5 m5 v5 h5
              exact (Defined.imp (kind_def s (l₀.comp ((m1.trans (m2.trans m5)).ground B)) (h2.comp (m5.ground B)) h5)
                (kind_def s (u₀.comp ((m1.trans (m2.trans m5)).ground B)) (h1.comp ((m2.trans m5).ground B)) h5)))
            (by
              refine allObj s ?_
              intro X6 C6 π6 m6 v6 h6
              exact (Defined.imp (sizeAt_def s (f₀.comp ((m1.trans (m2.trans m6)).ground B)) (h2.comp (m6.ground B)) h6)
                (sizeAt_def s (w₀.comp ((m1.trans (m2.trans m6)).ground B)) (h1.comp ((m2.trans m6).ground B)) h6))))))))))

#print axioms rowSizes_low
#print axioms sees_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
