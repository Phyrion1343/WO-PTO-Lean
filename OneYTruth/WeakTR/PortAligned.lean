import OneYTruth.WeakTR.PortHeatStep

/-! §3.1. Pair all ordinary words while retaining the same forest and decoration table. -/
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

structure Aligned (L : Class₂ A) (d f f' : Obj A) : Prop where
  off : OffReal L
  left : Total f d
  right : Total f' d
  pair : ∀ {i w w'}, lookup f i w → lookup f' i w' →
    ∃ c, Word (zero A) c w ∧ Word (zero A) c w' ∧ Facing L w w'

variable (cmp₀ : Aligned L d f f')
include cmp₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.links : Link f = Link f' := by
  funext j i y
  apply propext
  constructor
  · rintro ⟨_,h,q⟩
    obtain ⟨_,t⟩ := (cmp₀.right.2 _ (cmp₀.left.domain h)).exists
    obtain ⟨_,a,b,v⟩ := cmp₀.pair h t
    exact ⟨_,t,(v.address cmp₀.off a b).mp q⟩
  rintro ⟨_,h,q⟩
  obtain ⟨_,t⟩ := (cmp₀.left.2 _ (cmp₀.right.domain h)).exists
  obtain ⟨_,a,b,v⟩ := cmp₀.pair t h
  exact ⟨_,t,(v.address cmp₀.off a b).mpr q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.sizes : SizeAt f = SizeAt f' := by
  funext i c
  apply propext
  constructor
  · rintro ⟨_,h,q⟩
    obtain ⟨_,t⟩ := (cmp₀.right.2 _ (cmp₀.left.domain h)).exists
    obtain ⟨_,a,b,_⟩ := cmp₀.pair h t
    obtain rfl := word_length a q
    exact ⟨_,t,b⟩
  rintro ⟨_,h,q⟩
  obtain ⟨_,t⟩ := (cmp₀.left.2 _ (cmp₀.right.domain h)).exists
  obtain ⟨_,a,b,_⟩ := cmp₀.pair t h
  obtain rfl := word_length b q
  exact ⟨_,t,a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.heights : HeightAt f = HeightAt f' := by
  funext i c
  unfold HeightAt
  rw [cmp₀.sizes]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.words : HasWords f d := by
  refine ⟨fun _ _ _ p q => cmp₀.left.single p q,?_⟩
  intro i w p
  have m := cmp₀.left.domain p
  obtain ⟨_,q⟩ := (cmp₀.right.2 i m).exists
  obtain ⟨_,v,_⟩ := cmp₀.pair p q
  exact ⟨m,_,v⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.frame (h : Frame d p₀ f' l₀) : Frame d p₀ f l₀ := by
  refine ⟨h.size,h.edges,h.tree,cmp₀.left,h.data,cmp₀.words,?_,?_,?_,?_,?_⟩
  · unfold Earlier
    rw [cmp₀.links]
    exact h.prior
  · unfold Chains Meets
    rw [cmp₀.links]
    exact h.chains
  · unfold Ancestral
    rw [cmp₀.links]
    exact h.path
  · unfold Within Capacity
    rw [cmp₀.links,cmp₀.heights,cmp₀.sizes]
    exact h.targets
  unfold Point Packet Exit Owned
  rw [cmp₀.links,cmp₀.heights,cmp₀.sizes]
  exact h.points

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.lists : ListAt f u x j a t ↔ ListAt f' u x j a t := by
  unfold ListAt CutAt
  rw [cmp₀.links]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.warm : Warm f l₀ c x i ↔ Warm f' l₀ c x i := by
  unfold Warm Interior Cone
  rw [cmp₀.links]

#print axioms Aligned.frame
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
