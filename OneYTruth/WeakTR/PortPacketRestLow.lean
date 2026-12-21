import OneYTruth.WeakTR.PortPacketBoundary

/-! Recognizing the sleeping interval is a low formula. -/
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

theorem whole_def (v₀ : Shown B Γ p) (x₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Whole (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (uniform_def s (Expr.const _ (zero A)) h1 ((Expr.const _ (tag₀ A)).pair (x₀.comp (m1.ground B))) (v₀.comp (m1.ground B))))

theorem sleepWords_def (f₀ : Shown B Γ p) (r₀ : Shown B Γ q) (z₀ : Shown B Γ l) :
    Defined B Γ (fun τ => SleepWords (p τ) (q τ) (l τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (span_def s (r₀.comp ((m1.trans m2).ground B)) (z₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
      (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
      (whole_def s h2 (r₀.comp ((m1.trans m2).ground B))))))

theorem rest_def (n : ℕ) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (r₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Rest (p τ) (q τ) (l τ) (α τ) (β τ) n (γ τ)) := by
  exact (Defined.and (sleeping_def s n d₀ p₀ l₀ r₀ z₀)
    (sleepWords_def s f₀ r₀ z₀))

#print axioms rest_def

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
