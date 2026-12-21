import OneYTruth.WeakTR.PortPacketNap

/-! For fixed k all tests of a sleeping block are internal formulas. -/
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

theorem trio_low (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (r₀ : Shown B Γ l) (a₀ : Shown B Γ α) (i₀ : Shown B Γ β) (j₀ : Shown B Γ γ) (k₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Trio (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (Register.later_def s a₀ i₀)
    (Defined.and (Register.later_def s i₀ j₀)
    (Defined.and (Register.later_def s j₀ k₀)
    (Defined.and (Defined.arithmetic s (p₀.entry i₀ r₀))
    (Defined.and (Defined.arithmetic s (p₀.entry j₀ i₀))
    (Defined.and (Defined.arithmetic s (p₀.entry k₀ j₀))
    (Defined.and (Defined.arithmetic s (l₀.entry i₀ ((Expr.const _ (chipF A)).pair (Expr.const _ (zero A)))))
    (Defined.and (Defined.arithmetic s (l₀.entry j₀ ((Expr.const _ (chipG A)).pair (Expr.const _ (zero A)))))
    (Defined.arithmetic s (l₀.entry k₀ ((Expr.const _ (exitT A)).pair (Expr.const _ (zero A)))))))))))))

theorem nap_low (n : ℕ) (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (r₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Nap (p τ) (q τ) (l τ) n (α τ)) := by
  induction n generalizing X with
  | zero => exact Defined.arithmetic s (z₀.eq r₀)
  | succ n ih =>
    simp only [Nap]
    exact (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.and (ih (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (r₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)))
        (trio_low s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (r₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3 (z₀.comp ((m1.trans (m2.trans m3)).ground B)))))

theorem shield_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (r₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Shield (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
      (Defined.imp (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).mem (h1.comp (m2.ground B))))
      (Defined.imp (Defined.arithmetic s ((p₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
      ((span_def s (r₀.comp ((m1.trans m2).ground B)) (z₀.comp ((m1.trans m2).ground B)) h2)).neg))))

theorem sleeping_def (n : ℕ) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (r₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Sleeping (p τ) (q τ) (l τ) (α τ) n (β τ)) := by
  exact (Defined.and (Defined.arithmetic s (z₀.mem d₀))
    (Defined.and (nap_low s n p₀ l₀ r₀ z₀)
    (shield_low s d₀ p₀ r₀ z₀)))

#print axioms sleeping_def

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
