import OneYTruth.WeakTR.PortTreePrice

/-! Changing the numbering of children preserves their contribution. -/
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

structure Correspond (D : Class₂ A) (d p i e q v : Obj A) : Prop where
  low : WRel D
  ends : ∀ {j w}, D j w → mem j d ∧ mem w e
  lt : ∀ {j k w z}, D j w → D k z → (mem j k ↔ mem w z)
  left : ∀ {j}, mem j d → lookup p j i → ∃ w, D j w
  right : ∀ {w}, mem w e → lookup q w v → ∃ j, D j w
  edge : ∀ {j w}, D j w → (lookup p j i ↔ lookup q w v)

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
    (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include src mk₀ tgt mk₁

theorem Plan.same_sum (prev : Plan c ht V₀ T) (bank : Bank op T (zero A) cap)
    (corr : Correspond D d p₀ i e p₁ v)
    (ch : ∀ {j w x y}, D j w → lookup p₀ j i → V₀ d p₀ l₀ j x → V₀ e p₁ l₁ w y → x = y)
    (x₀ : Sum op (Child V₀ d p₀ l₀ i) d x)
    (y₀ : Sum op (Child V₀ e p₁ l₁ v) e y) : x = y := by
  refine Matches.same s bank (prev.children s src mk₀ i) src.size tgt.size
    (D:=D) ⟨corr.low,corr.ends,corr.lt,fun n r => corr.left n r.1,
    fun n r => corr.right n r.1,?_⟩ x₀ y₀
  intro j w z t
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨_,q⟩ := prev.price s tgt mk₁ (corr.ends t).2
    obtain rfl := ch t a b q
    exact ⟨(corr.edge t).mp a,q⟩
  rintro ⟨a,b⟩
  obtain ⟨_,q⟩ := prev.price s src mk₀ (corr.ends t).1
  have u := (corr.edge t).mpr a
  obtain rfl := ch t u q b
  exact ⟨u,q⟩

#print axioms Plan.same_sum

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
