import OneYTruth.WeakTR.PortTender

/-! The isolated, locked and simple games of §2.1 have the same finite moves away from direct points. -/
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


/-- The two simple games require a real prefix at the issuer. In the isolated
test (tag zero) a direct external or private call is also possible. -/
def Awake (o f u : Obj A) := o = tag₀ A ∨ ∃ i x, Link f i u x

def Act (J : Class₂ A) (o a p f l u z : Obj A) :=
  Awake o f u ∧ ∃ w j m v, lookup f u w ∧ Guards w ∧ MayRead f l u j ∧
     Tender J a w j m v ∧ Install p f l u m v z

def Turn (J : Class₂ A) (o a d p f l z : Obj A) :=
  SplitMove o d p f l z ∨ ∃ u, Bare d p l u ∧ ¬(o = tag₁ A ∧ u = zero A) ∧
    (BareMove o d p f l u z ∨ Act J o a p f l u z)

def RunMove (J : Class₂ A) (o a x z : Obj A) :=
  Framed z ∧ ∃ d p f l, x = Diagram d p f l ∧ Frame d p f l ∧ Turn J o a d p f l z

theorem awake_def (o₀ : Shown B Γ p) (f₀ : Shown B Γ q) (u₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Awake (p τ) (q τ) (l τ)) := by
  exact (Defined.or (Defined.arithmetic s (o₀.eq (Expr.const _ (tag₀ A))))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (link_def s (f₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) (u₀.comp ((m1.trans m2).ground B)) h2)))

theorem act_def (hh : Family B Γ H) (o₀ : Shown B Γ p) (a₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Act (H τ) (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (awake_def s o₀ f₀ u₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B))))
        (Defined.and (guards_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)))
        (Defined.and (may_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)))
        (Defined.and (Defined.or (privateAt_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
          (Defined.and (le_def s (h2.comp ((m3.trans m4).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))
            (Defined.and (Defined.or (pos_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (Expr.const _ (formal A)))
              (pos_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (Expr.const _ (star A))))
            (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem (h3.comp (m4.ground B))))
            (Defined.and (Defined.arithmetic s ((h3.comp (m4.ground B)).mem (h2.comp ((m3.trans m4).ground B))))
            (Defined.and (by
              refine allObj s ?_
              intro X5 C5 π5 m5 v5 h5
              refine allObj s ?_
              intro X6 C6 π6 m6 v6 h6
              exact (Defined.imp (address_def s (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h5.comp (m6.ground B)) h6)
                (le_def s (h5.comp (m6.ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)))))
            (hh (m1.trans (m2.trans (m3.trans m4))) (h3.comp (m4.ground B)) h4)))))))
        (install_def s (p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h3.comp (m4.ground B)) h4 (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))

theorem turn_def (hh : Family B Γ H) (o₀ : Shown B Γ p) (a₀ : Shown B Γ q) (d₀ : Shown B Γ l) (p₀ : Shown B Γ α) (f₀ : Shown B Γ β) (l₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Turn (H τ) (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.or (splitMove_def s o₀ d₀ p₀ f₀ l₀ z₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (bare_def s (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1)
        (Defined.and (Defined.neg (Defined.and (Defined.arithmetic s ((o₀.comp (m1.ground B)).eq (Expr.const _ (tag₁ A))))
          (Defined.arithmetic s (h1.eq (Expr.const _ (zero A))))))
        (Defined.or (bareMove_def s (o₀.comp (m1.ground B)) (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)))
          (act_def s (H:=H ∘ π1) (Spacing.reindex (G:=H) hh m1) (o₀.comp (m1.ground B)) (a₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B))))))))

theorem play_def (hh : Family B Γ H) (o₀ : Shown B Γ p) (a₀ : Shown B Γ q) (x₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => RunMove (H τ) (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (framed_def s z₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
        (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
        (turn_def s (H:=H ∘ (π1 ∘ π2 ∘ π3 ∘ π4)) (Spacing.reindex (G:=H) hh (m1.trans (m2.trans (m3.trans m4)))) (o₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4 (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))

#print axioms play_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
