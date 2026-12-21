import OneYTruth.WeakTR.PortTreeLater

/-! Subtrees off the active ancestor chain retain their entire price. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
    (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include src mk₀ tgt mk₁
variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

theorem Plan.clean (pl : Plan c ht V₀ T) (n : mem i x) (ne : ¬ Trace (lookup p₀) x i)
    (p : V₀ d p₀ l₀ i y) (q : V₀ e p₁ l₁ i z) : y = z := by
  induction ht using Nat.strong_induction_on generalizing V₀ T i y z with
  | h t ih =>
    have k : ¬lookup p₀ x i := fun r => ne (.edge r)
    refine pl.equal s src mk₀ tgt mk₁ (rw₀.stable s src n k) ?_
      (rw₀.mark s src n k) p q
    rintro b U a r prev j w u v ⟨l,rfl⟩ edge o o'
    subst t
    exact ih b (Nat.lt_succ_self _) prev l (fun c => ne (c.trans (.edge edge))) o o'

theorem Plan.unchanged (pl : Plan c ht V₀ T) (l : mem j x) (ne : ¬ Trace (lookup p₀) x j) :
    Child V₀ d p₀ l₀ i j y ↔ Child V₀ e p₁ l₁ i j y := by
  have n := src.tree.ord.1 _ rw₀.cut _ l
  have m := (rw₀.limit s).down tgt.tree.ord l
  have k := rw₀.prefix s src (j:=i) l
  constructor
  · rintro ⟨b,p⟩
    obtain ⟨_,q⟩ := pl.price s tgt mk₁ m
    obtain rfl := pl.clean s src mk₀ tgt mk₁ rw₀ l ne p q
    exact ⟨k.mp b,q⟩
  rintro ⟨b,q⟩
  obtain ⟨_,p⟩ := pl.price s src mk₀ n
  obtain rfl := pl.clean s src mk₀ tgt mk₁ rw₀ l ne p q
  exact ⟨k.mpr b,p⟩

#print axioms Plan.unchanged

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
