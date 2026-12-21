import OneYTruth.WeakTR.PortRightTables

/-! Arithmetic description of a matched initial stock, with existentially coded label tables. -/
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
theorem match_at (M : ℕ) (nK : Known B Γ n)
    (g₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α)
    (l₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Matches ht₀ M (n τ) (lookup (p τ)) (q τ) (l τ) (α τ) (β τ)) := by
  let P := fun (τ : X) (j₀ : N) => (Frame (q τ) (l τ) (α τ) (β τ) ∧ Single (lookup (p τ)) ∧ (∀ i x, lookup (p τ) i x → mem i (q τ) ∧ Le (slot A 7) x ∧ mem x (num A j₀)) ∧ (∀ i, mem i (q τ) → ∃ x, lookup (p τ) i x) ∧ (∀ i j x y, lookup (p τ) i x → lookup (p τ) j y → (mem i j ↔ mem x y)) ∧ (∀ i x y, lookup (p τ) i x → (Leg M (n τ) (zero A) x y ↔ ChildOf (lookup (p τ)) (l τ) i y)) ∧ (∀ i x, lookup (p τ) i x → ReadColumn ht₀ M (n τ) (lookup (p τ)) (α τ) (β τ) i x))
  have t : Defined B Γ (fun z => P z ((widthNo ht₀ M).app (n z))) := by
    refine (nK.apply (widthNo ht₀ M)).use (P:=P) ?_
    intro Y Δ π i r v
    have h := r.ground B
    exact match_def s ht₀ M (nK.comp r) (g₀.comp h) (d₀.comp h) (p₀.comp h)
      (f₀.comp h) (l₀.comp h) (Expr.num A v)
  refine t.congr ?_
  intro z
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,fun v => c _ _ v,d,fun u v => e _ _ _ _ u v,fun u => f _ _ _ u,fun u => g _ _ u⟩,
    fun v => ⟨v.frm,v.single,fun _ _ => v.ends,v.all,fun _ _ _ _ => v.order,fun _ _ _ => v.bottom,fun _ _ => v.rows⟩⟩

theorem stock_at (M : ℕ) (bk : WRel K) (nK : Known B Γ n)
    (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Stock ht₀ M (n τ) K (lookup (p τ)) (lookup (q τ)) (l τ) (α τ)) :=
  stock_def s ht₀ M nK bk g₀ h₀ l₀ u₀

theorem mounted_def (M : ℕ) (nK : Known B Γ n) (bk : WRel K) (z₀ : Shown B Γ p) (a₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Mounted ht₀ M (n τ) K (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair ((h4.comp ((m5.trans m6).ground B)).pair ((h5.comp (m6.ground B)).pair h6)))))
      (Defined.and (match_at s ht₀ M (nK.comp (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6)))))) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h4.comp ((m5.trans m6).ground B)) (h5.comp (m6.ground B)) h6)
      (Defined.and (stock_at s ht₀ M bk (nK.comp (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6)))))) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) h6 (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)))
      (by
        refine allObj s ?_
        intro X7 C7 π7 m7 v7 h7
        refine allObj s ?_
        intro X8 C8 π8 m8 v8 h8
        exact (Defined.imp (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8)))))).ground B)).entry (h7.comp (m8.ground B)) h8))
          (Defined.arithmetic s (h8.mem (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B))))))))))

#print axioms mounted_def
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
