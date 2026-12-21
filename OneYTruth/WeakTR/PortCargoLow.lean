import OneYTruth.WeakTR.PortDisplayLow

/-! Definitions of the letter and carrier clauses in the internal language. -/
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

theorem sameTail_low (h₀ : Shown B Γ p) (v₀ : Shown B Γ q) :
    Defined B Γ (fun τ => SameTail (p τ) (q τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.or (Defined.arithmetic s (h2.eq (Expr.const _ (formal A))))
          (Defined.or (Defined.arithmetic s (h2.eq (Expr.const _ (star A))))
          (Defined.arithmetic s (h2.eq (Expr.const _ (head A))))))
        (Defined.imp (pos_def s (v₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
        (pos_def s (h₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      exact (Defined.imp (Defined.arithmetic s (((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair ((h4.comp ((m5.trans m6).ground B)).pair ((Expr.const _ (tag₁ A)).pair ((h5.comp (m6.ground B)).pair h6)))).mem (v₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B))))
        (Defined.arithmetic s (((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair ((h4.comp ((m5.trans m6).ground B)).pair ((Expr.const _ (tag₁ A)).pair ((h5.comp (m6.ground B)).pair h6)))).mem (h₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)))))))

theorem rowLetters_low (r₀ : Shown B Γ p) (b₀ : Shown B Γ q) (c₀ : Shown B Γ l) (h₀ : Shown B Γ α) (z₀ : Shown B Γ β) (t₀ : Shown B Γ γ) (f₀ : Shown B Γ δ) (l₀ : Shown B Γ ε) (w₀ : Shown B Γ ζ) :
    Defined B Γ (fun τ => RowLetters (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ)) := by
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
      (Defined.imp (Defined.arithmetic s ((w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h3.comp (m4.ground B))))
      (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (h2.comp ((m3.trans m4).ground B)) h4))
      (Defined.and (Defined.imp (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).mem (h₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
          (by
            refine allObj s ?_
            intro X5 C5 π5 m5 v5 h5
            refine allObj s ?_
            intro X6 C6 π6 m6 v6 h6
            exact (Defined.imp (le_def s (h5.comp (m6.ground B)) (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)))
              (Defined.imp (Defined.or (Defined.arithmetic s (h6.eq (Expr.const _ (formal A))))
                (Defined.or (Defined.arithmetic s (h6.eq (Expr.const _ (star A))))
                (Defined.arithmetic s (h6.eq (Expr.const _ (head A))))))
              (Defined.imp (pos_def s (h4.comp ((m5.trans m6).ground B)) (h5.comp (m6.ground B)) h6)
              (pos_def s (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h5.comp (m6.ground B)) h6))))))
        (Defined.and (Defined.imp (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).mem (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
          (by
            refine allObj s ?_
            intro X7 C7 π7 m7 v7 h7
            refine allObj s ?_
            intro X8 C8 π8 m8 v8 h8
            exact (Defined.imp (sizeAt_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m7.trans m8))))).ground B)) (h2.comp ((m3.trans (m4.trans (m7.trans m8))).ground B)) (h7.comp (m8.ground B)))
              (Defined.imp (coord_low s (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m7.trans m8))))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m7.trans m8))))).ground B)) (h2.comp ((m3.trans (m4.trans (m7.trans m8))).ground B)) (h7.comp (m8.ground B)) h8)
              (by
                refine allObj s ?_
                intro X9 C9 π9 m9 v9 h9
                exact (Defined.imp (span_def s (h8.comp (m9.ground B)) (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m7.trans (m8.trans m9)))))).ground B)) h9)
                  (pos_def s (h3.comp ((m4.trans (m7.trans (m8.trans m9))).ground B)) h9 (Expr.const _ (star A)))))))))
        (Defined.imp ((Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).mem (h₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))).neg
          (sameTail_low s (h3.comp (m4.ground B)) h4)))))))))

theorem chipView_low (r₀ : Shown B Γ p) (b₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (i₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (x₀ : Shown B Γ δ) (k₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => ChipView (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.and (Defined.imp (Defined.arithmetic s (x₀.mem r₀))
      (Defined.and (kind_def s l₀ i₀ (Expr.const _ (solid A)))
        (Defined.and (sizeAt_def s f₀ i₀ b₀)
        (owned_def s f₀ i₀ u₀ b₀))))
    (Defined.imp ((Defined.arithmetic s (x₀.mem r₀))).neg
      (Defined.and (kind_def s l₀ i₀ k₀)
        (by
          refine exObj s ?_
          intro X1 C1 π1 m1 v1 h1
          exact (Defined.and (heightAt_def s (f₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) h1)
            (Defined.and (sizeAt_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)
            (owned_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) h1)))))))

theorem payload_low (r₀ : Shown B Γ p) (b₀ : Shown B Γ q) (a₀ : Shown B Γ l) (p₀ : Shown B Γ α) (l₀ : Shown B Γ β) (w₀ : Shown B Γ γ) (t₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Payload (Image (p τ) (zero A)) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (im_low s (r₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (Expr.const _ (zero A)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)))
        (Defined.imp (im_low s (r₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (Expr.const _ (zero A)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)))
        (Defined.imp (belongs_def s (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h4.comp (m5.ground B)))
        (Defined.imp (kind_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) h5)
        (chipView_low s (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (w₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) h5))))))
    (by
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      exact (Defined.imp (im_low s (r₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (Expr.const _ (zero A)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) (h7.comp ((m8.trans m9).ground B)))
        (Defined.imp (im_low s (r₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (Expr.const _ (zero A)) (h8.comp (m9.ground B)) h9)
        (Defined.imp (viaT_def s (p₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (l₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h7.comp ((m8.trans m9).ground B)) h9)
        (Defined.imp (kind_def s (l₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h7.comp ((m8.trans m9).ground B)) (Expr.const _ (exitT A)))
        (Defined.and (kind_def s (t₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) (Expr.const _ (exitT A)))
          (Defined.and (sizeAt_def s (w₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) (Expr.const _ (tag₁ A)))
          (owned_def s (w₀.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) (h8.comp (m9.ground B)) (Expr.const _ (tag₁ A)))))))))))


#print axioms payload_low
#print axioms rowLetters_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
