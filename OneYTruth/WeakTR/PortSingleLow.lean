import OneYTruth.WeakTR.PortSinglePayment

/-! Arithmetic definitions of the one-group moves and the red invariant. -/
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
theorem ordinaryTurn_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => OrdinaryTurn (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (ordinary_def s (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))
      (Defined.and (link_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)))
        (Defined.and (Defined.neg (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans m4)).ground B)).eq (Expr.const _ (zero A))))
              (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).eq (Expr.const _ (tag₁ A))))))
          (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem h4))
            (Defined.and (listAt_low s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) h4 (h3.comp (m4.ground B)))
              (result_low s (p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))

theorem singleTurn_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => SingleTurn (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (splitMove_def s (Expr.const _ (tag₁ A)) d₀ p₀ f₀ l₀ z₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (bare_def s (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1)
        (Defined.and (Defined.neg (Defined.arithmetic s (h1.eq (Expr.const _ (zero A)))))
          (Defined.or (erase_def s (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)))
            (Defined.or (ordinaryTurn_def s (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)))
              (Defined.or (by
                  refine exObj s ?_
                  intro X2 C2 π2 m2 v2 h2
                  refine exObj s ?_
                  intro X3 C3 π3 m3 v3 h3
                  exact (heatStep_def s (d₀.comp ((m1.trans (m2.trans m3)).ground B)) (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3 (z₀.comp ((m1.trans (m2.trans m3)).ground B))))
                (Defined.and (ordinary_def s (l₀.comp (m1.ground B)) h1)
                  (Defined.and (link_def s (f₀.comp (m1.ground B)) (Expr.const _ (tag₁ A)) h1 (Expr.const _ (zero A)))
                    (by
                      refine exObj s ?_
                      intro X2 C2 π2 m2 v2 h2
                      exact (Defined.and (Defined.arithmetic s (h2.ordinal))
                        (delta_def s (p₀.comp ((m1.trans m2).ground B)) (f₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (z₀.comp ((m1.trans m2).ground B))))))))))))))

theorem allRed_def (d₀ : Shown B Γ p) (l₀ : Shown B Γ q) (g₀ : Shown B Γ l) :
    Defined B Γ (fun τ => AllRed (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem g₀))
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
        (Defined.imp (ordinary_def s (l₀.comp (m1.ground B)) h1)
          (Defined.arithmetic s (h1.mem (g₀.comp (m1.ground B))))))))

theorem singleMove_low (A : Numbers B) : WRel (SingleMove (A:=A)) := by
  intro X Γ x y x₀ y₀
  exact (Defined.and (framed_def s y₀)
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
        (singleTurn_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4 (y₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
