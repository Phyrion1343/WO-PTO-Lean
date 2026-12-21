import OneYTruth.WeakTR.PortRightLowMatch

/-! Set-coded receipt coverage can be used inside comprehension and ordinal induction. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
open Local.Diagram.Static.Rows
theorem stock_test (M : ℕ) (nK : Known B Γ n) (bk : WRel K) (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => (Single (lookup (q τ)) ∧
      (∀ x v, lookup (q τ) x v → ∃ a e i m, v = pair a e ∧ lookup (p τ) i x ∧ MarkAt (l τ) i m ∧
        Receipt ht₀ M (n τ) K x a e m ∧ Le e (α τ)) ∧
      (∀ i x m, lookup (p τ) i x → MarkAt (l τ) i m → m ≠ zero A → ∃ v, lookup (q τ) x v) ∧
      (∀ y, Le (slot A 7) y → mem y (α τ) → (∃ i, lookup (p τ) i y) ∨ HiddenAt (lookup (q τ)) y))) := by
  exact (Defined.and (single_def s h₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          refine exObj s ?_
          intro X4 C4 π4 m4 v4 h4
          refine exObj s ?_
          intro X5 C5 π5 m5 v5 h5
          refine exObj s ?_
          intro X6 C6 π6 m6 v6 h6
          exact (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).eq ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair (h4.comp ((m5.trans m6).ground B)))))
            (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).entry (h5.comp (m6.ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B))))
            (Defined.and (markAt_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h5.comp (m6.ground B)) h6)
            (Defined.and (receipt_def s ht₀ M bk (nK.comp (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6)))))) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h4.comp ((m5.trans m6).ground B)) h6)
            (le_def s (h4.comp ((m5.trans m6).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B))))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m7.trans (m8.trans m9)).ground B)).entry (h7.comp ((m8.trans m9).ground B)) (h8.comp (m9.ground B))))
        (Defined.imp (markAt_def s (l₀.comp ((m7.trans (m8.trans m9)).ground B)) (h7.comp ((m8.trans m9).ground B)) h9)
        (Defined.imp ((Defined.arithmetic s (h9.eq (Expr.const _ (zero A))))).neg
        (by
          refine exObj s ?_
          intro X10 C10 π10 m10 v10 h10
          exact (Defined.arithmetic s ((h₀.comp ((m7.trans (m8.trans (m9.trans m10))).ground B)).entry (h8.comp ((m9.trans m10).ground B)) h10)))))))
    (by
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (le_def s (Expr.const _ (slot A 7)) h11)
        (Defined.imp (Defined.arithmetic s (h11.mem (u₀.comp (m11.ground B))))
        (Defined.or (by
            refine exObj s ?_
            intro X12 C12 π12 m12 v12 h12
            exact (Defined.arithmetic s ((g₀.comp ((m11.trans m12).ground B)).entry h12 (h11.comp (m12.ground B)))))
          (by
            refine exObj s ?_
            intro X13 C13 π13 m13 v13 h13
            refine exObj s ?_
            intro X14 C14 π14 m14 v14 h14
            refine exObj s ?_
            intro X15 C15 π15 m15 v15 h15
            exact (Defined.and (Defined.arithmetic s ((h₀.comp ((m11.trans (m13.trans (m14.trans m15))).ground B)).entry (h13.comp ((m14.trans m15).ground B)) ((h14.comp (m15.ground B)).pair h15)))
              (Defined.and (le_def s (h14.comp (m15.ground B)) (h11.comp ((m13.trans (m14.trans m15)).ground B)))
              (Defined.arithmetic s ((h11.comp ((m13.trans (m14.trans m15)).ground B)).mem h15))))))))))))

theorem stock_def (M : ℕ) (nK : Known B Γ n) (bk : WRel K)
    (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Stock ht₀ M (n τ) K (lookup (p τ)) (lookup (q τ)) (l τ) (α τ)) := by
  refine (stock_test s ht₀ M nK bk g₀ h₀ l₀ u₀).congr ?_
  intro z
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,fun v => b _ _ v,fun u => c _ _ _ u,fun u => d _ u⟩,
    fun v => ⟨v.single,fun _ _ => v.read,fun _ _ _ => v.charge,fun _ => v.cover⟩⟩

#print axioms stock_def

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
