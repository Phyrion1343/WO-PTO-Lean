import OneYTruth.WeakTR.PortReflectLow

/-! Coding the comparison of attached one-port forests on a finite row. -/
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

variable {η ι θ χ μ ν ξ : X → Obj A}


def MirrorTest (lib base r u d p f l e q w t : Obj A) :=
  OrderTest r d e ∧
  (∀ i v z, Image r (zero A) i v → (lookup q v z ↔
    (RootAt p i ∧ z = u) ∨ ∃ j, lookup p i j ∧ Image r (zero A) j z)) ∧
  (∀ i v z, Image r (zero A) i v → lookup l i z → lookup t v z) ∧
  (∀ i v, Image r (zero A) i v → v ≠ zero A) ∧
  ∀ i v x y, Image r (zero A) i v → lookup f i x → lookup w v y →
    ∃ c, Word (zero A) c x ∧ Word (zero A) c y ∧ Reflects (Image r (zero A)) lib base x y

omit [Nonempty N] [Nonempty R] in
theorem mirrored_iff : MirrorTest lib base r u d p₀ f l₀ e p₁ f' l₁ ↔
    Mirrored (Image r (zero A)) lib base u d p₀ f l₀ e p₁ f' l₁ := by
  constructor
  · rintro ⟨⟨u,h,v,w⟩,n,m,a,z⟩
    exact ⟨image_low s _ _,u,fun t => h _ _ t,v,fun a b => w _ _ _ _ a b,
      fun a => n _ _ _ a,fun a b => m _ _ _ a b,fun _ _ b => a _ _ b,fun a b c => z _ _ _ _ a b c⟩
  intro p
  exact ⟨⟨p.single,fun _ _ m => p.ends m,p.all,fun _ _ _ _ a b => p.lt a b⟩,
    fun _ _ _ a => p.parent a,fun _ _ _ a b => p.label a b,fun _ _ b => p.off b,
    fun _ _ _ _ a b c => p.word a b c⟩

theorem mirror_test_low (lib base : Obj A) (r₀ : Shown B Γ p) (u₀ : Shown B Γ q) (d₀ : Shown B Γ l) (p₀ : Shown B Γ α) (f₀ : Shown B Γ β) (l₀ : Shown B Γ γ) (e₀ : Shown B Γ δ) (q₀ : Shown B Γ ε) (w₀ : Shown B Γ ζ) (t₀ : Shown B Γ η) :
    Defined B Γ (fun τ => MirrorTest lib base (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) := by
  exact (Defined.and (order_test s r₀ d₀ e₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp ((m2.trans m3).ground B))) (h2.comp (m3.ground B))))
        (Defined.iff (Defined.arithmetic s ((q₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
          (Defined.or (Defined.and (rootAt_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)))
              (Defined.arithmetic s (h3.eq (u₀.comp ((m1.trans (m2.trans m3)).ground B)))))
            (by
              refine exObj s ?_
              intro X4 C4 π4 m4 v4 h4
              exact (Defined.and (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4))
                (Defined.arithmetic s ((r₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry ((Expr.const _ (zero A)).pair h4) (h3.comp (m4.ground B))))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m5.trans (m6.trans m7)).ground B)).entry ((Expr.const _ (zero A)).pair (h5.comp ((m6.trans m7).ground B))) (h6.comp (m7.ground B))))
        (Defined.imp (Defined.arithmetic s ((l₀.comp ((m5.trans (m6.trans m7)).ground B)).entry (h5.comp ((m6.trans m7).ground B)) h7))
        (Defined.arithmetic s ((t₀.comp ((m5.trans (m6.trans m7)).ground B)).entry (h6.comp (m7.ground B)) h7)))))
    (Defined.and (by
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m8.trans m9).ground B)).entry ((Expr.const _ (zero A)).pair (h8.comp (m9.ground B))) h9))
        ((Defined.arithmetic s (h9.eq (Expr.const _ (zero A))))).neg))
    (by
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      refine allObj s ?_
      intro X12 C12 π12 m12 v12 h12
      refine allObj s ?_
      intro X13 C13 π13 m13 v13 h13
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)).entry ((Expr.const _ (zero A)).pair (h10.comp ((m11.trans (m12.trans m13)).ground B))) (h11.comp ((m12.trans m13).ground B))))
        (Defined.imp (Defined.arithmetic s ((f₀.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)).entry (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h12.comp (m13.ground B))))
        (Defined.imp (Defined.arithmetic s ((w₀.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)).entry (h11.comp ((m12.trans m13).ground B)) h13))
        (by
          refine exObj s ?_
          intro X14 C14 π14 m14 v14 h14
          exact (Defined.and (word_low s (Expr.const _ (zero A)) h14 (h12.comp ((m13.trans m14).ground B)))
            (Defined.and (word_low s (Expr.const _ (zero A)) h14 (h13.comp (m14.ground B)))
            (reflects_low s (r₀.comp ((m10.trans (m11.trans (m12.trans (m13.trans m14)))).ground B)) (Expr.const _ lib) (Expr.const _ base) (h12.comp ((m13.trans m14).ground B)) (h13.comp (m14.ground B))))))))))))))

theorem mirrored_low (lib base : Obj A) (r₀ : Shown B Γ p) (u₀ : Shown B Γ q) (d₀ : Shown B Γ l)
    (p₀ : Shown B Γ α) (f₀ : Shown B Γ β) (l₀ : Shown B Γ γ)
    (e₀ : Shown B Γ δ) (q₀ : Shown B Γ ε) (w₀ : Shown B Γ ζ) (t₀ : Shown B Γ η) :
    Defined B Γ (fun τ => Mirrored (Image (p τ) (zero A)) lib base (q τ) (l τ) (α τ) (β τ)
      (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) :=
  (mirror_test_low s lib base r₀ u₀ d₀ p₀ f₀ l₀ e₀ q₀ w₀ t₀).congr (fun _ => mirrored_iff s)

#print axioms mirrored_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
