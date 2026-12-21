import OneYTruth.WeakTR.PortMoves

/-! The same seam list, root multiplicity, mark and heat copy count can be used on both sides. -/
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

variable {o : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AlignedState.frames (h : AlignedState L y z) : Framed y ∧ Framed z := by
  obtain ⟨_,_,_,_,_,rfl,rfl,u,v,_⟩ := h
  exact ⟨⟨_,_,_,_,rfl,u⟩,_,_,_,_,rfl,v⟩

variable (cmp₀ : Aligned L d f f') (frm : Frame d p₀ f' l₀)
include cmp₀ frm

theorem Aligned.splitMove (h : SplitMove o d p₀ f' l₀ z) :
    ∃ y, SplitMove o d p₀ f l₀ y ∧ AlignedState L y z := by
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨_,p,q⟩ := cmp₀.divide s frm b
  exact ⟨_,⟨_,_,_,a,p⟩,q⟩

theorem Aligned.realMove (h : RealMove o p₀ f' l₀ u z) :
    ∃ y, RealMove o p₀ f l₀ u y ∧ AlignedState L y z := by
  obtain ⟨_,_,_,_,a,b,c,n,t,v⟩ := h
  obtain ⟨_,p,q⟩ := cmp₀.result s frm b v
  exact ⟨_,⟨_,_,_,_,cmp₀.canPay.mpr a,by rw [cmp₀.links]; exact b,c,n,cmp₀.lists.mpr t,p⟩,q⟩

omit frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.resetAt : ResetAt o f l₀ u ↔ ResetAt o f' l₀ u := by
  unfold ResetAt
  rw [cmp₀.links,cmp₀.canPay]

theorem Aligned.bareMove (n : mem u d) (h : BareMove o d p₀ f' l₀ u z) (r : Framed z) :
    ∃ y, BareMove o d p₀ f l₀ u y ∧ AlignedState L y z := by
  rcases h with a|b|⟨_,_,c⟩|⟨k,_,e,h⟩
  · obtain ⟨_,p,q⟩ := cmp₀.erase s frm n a
    exact ⟨_,.inl p,q⟩
  · obtain ⟨_,p,q⟩ := cmp₀.realMove s frm b
    exact ⟨_,.inr (.inl p),q⟩
  · obtain ⟨_,p,q⟩ := cmp₀.heat s frm c r
    exact ⟨_,.inr (.inr (.inl ⟨_,_,p⟩)),q⟩
  obtain ⟨_,p,q⟩ := cmp₀.delta s frm n h
  exact ⟨_,.inr (.inr (.inr ⟨cmp₀.resetAt.mpr k,_,e,p⟩)),q⟩

#print axioms Aligned.bareMove

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
