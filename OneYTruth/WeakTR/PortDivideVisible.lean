import OneYTruth.WeakTR.PortInsertionPay

/-! A marked column is visible. Its last descendant need not be visible. -/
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


variable (vis : Frame e p₁ f' l₁) (raw : Frame d p₀ f l₀)
    (au : Audience k₀ D reds e p₁ l₁ d p₀ f l₀)
    (cut : D x' x) (ex : Exposed d p₀ l₀ x m)
include vis raw au

omit vis s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Audience.split_column (q : Exposed d p₀ l₀ x m) : ∃ i, D i x := by
  obtain ⟨_,l⟩ := q.2.1
  refine (au.showAt _).mpr ⟨raw.data.domain l,?_⟩
  rintro ⟨_,_,_,nap,h⟩
  exact nap.1.split raw q h

include cut ex

theorem Audience.exposed : Exposed e p₁ l₁ x' m := by
  obtain ⟨w,l,r⟩ := ex.1
  have n := (au.spine.ends cut).1
  obtain ⟨_,u⟩ := precedes vis.size ((at_zero vis.tree.ord).resolve_left
    (by rintro rfl; exact SetTree.zero _ _ n))
  refine ⟨⟨_,u,au.spine.under_last s vis.tree raw.tree cut r l u⟩,
    au.label cut ex.2.1,ex.2.2.1,?_⟩
  intro i q h
  obtain ⟨_,t⟩ := au.spine.all _ (q.inside n vis.tree.inside)
  exact au.label t (ex.2.2.2 _ (au.spine.up s vis.tree raw.tree cut t q)
    (by rintro rfl; exact h (au.spine.inj vis.tree.ord t cut)))

#print axioms Audience.exposed

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
