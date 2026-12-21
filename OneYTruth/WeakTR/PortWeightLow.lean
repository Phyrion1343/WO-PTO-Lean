import OneYTruth.WeakTR.PortWeightFee

/-! The weight definition uses only the base class of formulas, including its internal sort. -/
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

def RankTest (J : Class₂ A) (a g t : Obj A) :=
  Graph.OnDomain (SetTree.V A) g a ∧ Graph.Onto (SetTree.V A) g t ∧
    ∀ x i, lookup g x i → ∀ j, mem j i ↔ ∃ y, mem y a ∧ J y x ∧ lookup g y j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem rank_iff : RankTest J a g t ↔ Positions a J g t :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.domain,h.onto,h.predecessors⟩⟩

theorem fee_ahead_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (x₀ : Shown B Γ β) (y₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => AheadOf (DirectG (p τ) (q τ) (l τ) (α τ)) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (directG_low s (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) (x₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
      (Defined.and (directG_low s (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) (y₀.comp ((m1.trans m2).ground B)) h2)
      (Defined.or (Defined.arithmetic s (h2.mem (h1.comp (m2.ground B))))
        (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).eq h2))
          (Defined.arithmetic s ((x₀.comp ((m1.trans m2).ground B)).mem (y₀.comp ((m1.trans m2).ground B)))))))))

theorem fee_rank_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (a₀ : Shown B Γ β) (g₀ : Shown B Γ γ) (t₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => RankTest (AheadOf (DirectG (p τ) (q τ) (l τ) (α τ))) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (Defined.arithmetic s (g₀.domain a₀))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.iff (Defined.arithmetic s (h1.mem (t₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry h2 (h1.comp (m2.ground B)))))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m3.trans m4).ground B)).entry (h3.comp (m4.ground B)) h4))
        (by
          refine allObj s ?_
          intro X5 C5 π5 m5 v5 h5
          exact (Defined.iff (Defined.arithmetic s (h5.mem (h4.comp (m5.ground B))))
            (by
              refine exObj s ?_
              intro X6 C6 π6 m6 v6 h6
              exact (Defined.and (Defined.arithmetic s (h6.mem (a₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B))))
                (Defined.and (fee_ahead_low s (d₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (p₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (l₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (i₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) h6 (h3.comp ((m4.trans (m5.trans m6)).ground B)))
                (Defined.arithmetic s ((g₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).entry h6 (h5.comp (m6.ground B)))))))))))))

theorem fee_sorted_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (g₀ : Shown B Γ β) (x₀ : Shown B Γ γ) (y₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Sorted (DirectG (p τ) (q τ) (l τ) (α τ)) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((g₀.comp (m1.ground B)).entry h1 (x₀.comp (m1.ground B))))
      (directG_low s (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1 (y₀.comp (m1.ground B)))))

theorem fee_jump_low (c : WRel op) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (g₀ : Shown B Γ β) (j₀ : Shown B Γ γ) (x₀ : Shown B Γ δ) (y₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Jump op (Sorted (DirectG (p τ) (q τ) (l τ) (α τ)) (β τ)) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (by
        refine allObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact ((fee_sorted_low s (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) (g₀.comp (m1.ground B)) (j₀.comp (m1.ground B)) h1)).neg)
      (Defined.arithmetic s (x₀.eq y₀)))
    (by
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (fee_sorted_low s (d₀.comp (m2.ground B)) (p₀.comp (m2.ground B)) (l₀.comp (m2.ground B)) (i₀.comp (m2.ground B)) (g₀.comp (m2.ground B)) (j₀.comp (m2.ground B)) h2)
        (c h2 ((x₀.comp (m2.ground B)).pair (y₀.comp (m2.ground B)))))))

theorem fee_tally_low (c : WRel op) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (g₀ : Shown B Γ β) (t₀ : Shown B Γ γ) (f₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => TallyTest op (Sorted (DirectG (p τ) (q τ) (l τ) (α τ)) (β τ)) (γ τ) (δ τ)) := by
  exact (Defined.and (Defined.arithmetic s (f₀.entry (Expr.const _ (zero A)) (Expr.const _ (zero A))))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))
        (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) h3))
        (Defined.arithmetic s ((h2.comp (m3.ground B)).eq h3)))))
    (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (Defined.arithmetic s ((h4.comp (m5.ground B)).mem (t₀.comp ((m4.trans m5).ground B))))
        (Defined.imp (Defined.arithmetic s (h5.mem (Expr.const _ (omega A))))
        (Defined.imp (Register.later_def s (h4.comp (m5.ground B)) h5)
        (by
          refine allObj s ?_
          intro X6 C6 π6 m6 v6 h6
          exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m4.trans (m5.trans m6)).ground B)).entry (h4.comp ((m5.trans m6).ground B)) h6))
            (by
              refine exObj s ?_
              intro X7 C7 π7 m7 v7 h7
              exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).entry (h5.comp ((m6.trans m7).ground B)) h7))
                (fee_jump_low s c (d₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (p₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (l₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (i₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (g₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h6.comp (m7.ground B)) h7)))))))))))

theorem fee_low (c : WRel op) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Fee op (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  have h : Defined B Γ (fun τ => ∃ x, (∃ a g t,
      (∀ u, mem u a ↔ ∃ m, DirectG (p τ) (q τ) (l τ) (α τ) u m) ∧
      RankTest (AheadOf (DirectG (p τ) (q τ) (l τ) (α τ))) a g t ∧
      ∃ f, TallyTest op (Sorted (DirectG (p τ) (q τ) (l τ) (α τ)) g) t f ∧ lookup f t x) ∧
      Register.Later x (β τ) ∧ IsOrd (β τ)) := (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        refine exObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.and (by
            refine allObj s ?_
            intro X5 C5 π5 m5 v5 h5
            exact (Defined.iff (Defined.arithmetic s (h5.mem (h2.comp ((m3.trans (m4.trans m5)).ground B))))
              (by
                refine exObj s ?_
                intro X6 C6 π6 m6 v6 h6
                exact (directG_low s (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (i₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h5.comp (m6.ground B)) h6))))
          (Defined.and (fee_rank_low s (d₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (i₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
          (by
            refine exObj s ?_
            intro X7 C7 π7 m7 v7 h7
            exact (Defined.and (fee_tally_low s c (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m7)))).ground B)) (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m7)))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m7)))).ground B)) (i₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m7)))).ground B)) (h3.comp ((m4.trans m7).ground B)) (h4.comp (m7.ground B)) h7)
              (Defined.arithmetic s (h7.entry (h4.comp (m7.ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m7))).ground B)))))))))
      (Defined.and (Register.later_def s h1 (w₀.comp (m1.ground B)))
      (Defined.arithmetic s ((w₀.comp (m1.ground B)).ordinal)))))

  exact h.congr (by intro τ; simp only [Fee,Weight,NaturalSum,Prices.Sum,rank_iff,tally_iff])

#print axioms fee_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
