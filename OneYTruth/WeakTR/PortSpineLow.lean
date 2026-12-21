import OneYTruth.WeakTR.PortInitial

/-! Definability of the rooted spine and its charged suffixes. -/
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


def OrderTest (r d e : Obj A) :=
  Single (Image r (zero A)) ∧
  (∀ i v, Image r (zero A) i v → mem i d ∧ mem v e) ∧
  (∀ i, mem i d → ∃ v, Image r (zero A) i v) ∧
  ∀ i j v z, Image r (zero A) i v → Image r (zero A) j z → (mem i j ↔ mem v z)

theorem order_test (r₀ : Shown B Γ p) (d₀ : Shown B Γ q) (e₀ : Shown B Γ l) :
    Defined B Γ (fun τ => OrderTest (p τ) (q τ) (l τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp ((m2.trans m3).ground B))) (h2.comp (m3.ground B))))
        (Defined.imp (Defined.arithmetic s ((r₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp ((m2.trans m3).ground B))) h3))
        (Defined.arithmetic s ((h2.comp (m3.ground B)).eq h3)))))
    (Defined.and (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m4.trans m5).ground B)).entry ((Expr.const _ (zero A)).pair (h4.comp (m5.ground B))) h5))
        (Defined.and (Defined.arithmetic s ((h4.comp (m5.ground B)).mem (d₀.comp ((m4.trans m5).ground B))))
          (Defined.arithmetic s (h5.mem (e₀.comp ((m4.trans m5).ground B)))))))
    (Defined.and (by
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      exact (Defined.imp (Defined.arithmetic s (h6.mem (d₀.comp (m6.ground B))))
        (by
          refine exObj s ?_
          intro X7 C7 π7 m7 v7 h7
          exact (Defined.arithmetic s ((r₀.comp ((m6.trans m7).ground B)).entry ((Expr.const _ (zero A)).pair (h6.comp (m7.ground B))) h7)))))
    (by
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry ((Expr.const _ (zero A)).pair (h8.comp ((m9.trans (m10.trans m11)).ground B))) (h10.comp (m11.ground B))))
        (Defined.imp (Defined.arithmetic s ((r₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry ((Expr.const _ (zero A)).pair (h9.comp ((m10.trans m11).ground B))) h11))
        (Defined.iff (Defined.arithmetic s ((h8.comp ((m9.trans (m10.trans m11)).ground B)).mem (h9.comp ((m10.trans m11).ground B))))
          (Defined.arithmetic s ((h10.comp (m11.ground B)).mem h11)))))))))


def SpineTest (r d p e q : Obj A) :=
  OrderTest r d e ∧ ∀ i v w, Image r (zero A) i v →
    (lookup q v w ↔ ∃ j, lookup p i j ∧ Image r (zero A) j w)

omit [Nonempty N] [Nonempty R] in
theorem spine_iff : SpineTest r d p₀ e p₁ ↔ Spine (Image r (zero A)) d p₀ e p₁ := by
  constructor
  · rintro ⟨⟨u,h,v,w⟩,n⟩
    exact ⟨image_low s _ _,u,fun t => h _ _ t,v,fun a b => w _ _ _ _ a b,fun a => n _ _ _ a⟩
  intro p
  exact ⟨⟨p.single,fun _ _ m => p.ends m,p.all,fun _ _ _ _ a b => p.lt a b⟩,
    fun _ _ _ a => p.parent a⟩

theorem spine_test_low (r₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (e₀ : Shown B Γ α) (q₀ : Shown B Γ β) :
    Defined B Γ (fun τ => SpineTest (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (order_test s r₀ d₀ e₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp ((m2.trans m3).ground B))) (h2.comp (m3.ground B))))
        (Defined.iff (Defined.arithmetic s ((q₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
          (by
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            exact (Defined.and (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4))
              (Defined.arithmetic s ((r₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry ((Expr.const _ (zero A)).pair h4) (h3.comp (m4.ground B))))))))))


theorem spine_low (r₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l)
    (e₀ : Shown B Γ α) (q₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Spine (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ)) :=
  (spine_test_low s r₀ d₀ p₀ e₀ q₀).congr (fun _ => spine_iff s)

theorem hidden_low (r₀ : Shown B Γ p) (p₀ : Shown B Γ q) (q₀ : Shown B Γ l) (i₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Hidden (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (Defined.arithmetic s ((r₀.comp (m1.ground B)).entry ((Expr.const _ (zero A)).pair (i₀.comp (m1.ground B))) h1))
        (trace_parent_def s (q₀.comp (m1.ground B)) (w₀.comp (m1.ground B)) h1)))
    (Defined.and (by
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m2.trans m3).ground B)).entry ((Expr.const _ (zero A)).pair (h2.comp (m3.ground B))) h3))
        (Defined.imp (trace_parent_def s (q₀.comp ((m2.trans m3).ground B)) (w₀.comp ((m2.trans m3).ground B)) h3)
        (trace_parent_def s (p₀.comp ((m2.trans m3).ground B)) (i₀.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))))
    (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m4.trans m5).ground B)).entry ((Expr.const _ (zero A)).pair (h4.comp (m5.ground B))) h5))
        (Defined.imp (trace_parent_def s (p₀.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) (i₀.comp ((m4.trans m5).ground B)))
        (Defined.arithmetic s (h5.mem (w₀.comp ((m4.trans m5).ground B)))))))))

#print axioms spine_low
#print axioms hidden_low

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
