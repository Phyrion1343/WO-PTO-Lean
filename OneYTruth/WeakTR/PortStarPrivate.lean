import OneYTruth.WeakTR.PortStarCover

/-! At nonroots the sealed word has exactly the original real front, followed only by private pieces. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CoverStars.mask (p : CoverStars t w z) (n : Narrow b w)
    (u : Word (zero A) c z) : StarMask t b w z := by
  intro a d y v
  have h := (u.limits v).2.1
  obtain ⟨_,k,⟨rfl,rfl⟩|⟨_,rfl⟩⟩ := (p.part (i:=d)).mp ⟨v,h,.inr rfl⟩
  · exact .inr ⟨rfl,n _ (.inr ⟨_,_,k⟩),fun _ q => ⟨_,_,k.1,q⟩⟩
  exact .inl k.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CoverStars.alphabet (p : CoverStars t w z) (n : SimpleLetters w)
    (h : RealFirst w) (u : Word (zero A) c w) : ClosedAlphabet z := by
  rintro i y ⟨_,_,v⟩
  obtain ⟨_,k,⟨_,rfl⟩|⟨ne,rfl⟩⟩ := p.part.mp v
  · exact .inr ⟨_,_,rfl⟩
  rcases n _ _ ⟨_,_,k⟩ with m|m|m|⟨rfl,rfl⟩
  · exact .inl m
  · exact .inr m
  · exact (ne m).elim
  obtain ⟨_,a⟩ := h
  exact (Outside.ne (.inr (.inr rfl)) _ (u.unique ⟨_,_,k⟩ a)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.initial (p : Facing L w z) (o : OffReal L)
    (u : Word (zero A) c w) (v : Word (zero A) c z) (h : Initial w) : Initial z := by
  intro i j x a b
  obtain ⟨_,m⟩ := h _ _ _ ((p.address o u v).mpr a) b
  exact ⟨_,(p.address o u v).mp m⟩

theorem CoverStars.plain (p : CoverStars t w z) (o : IsOrd b)
    (n : Narrow b w) (h : SimpleLetters w) (k : RealFirst w) (m : Initial w)
    (u : Word (zero A) c w) (v : Word (zero A) c z) : Plain z := by
  have cmp := (p.mask n v).compare (d:=b) (r:=b) o
  have off := change_off b t b b b
  obtain ⟨_,a⟩ := k
  exact plain_of_alphabet s v ⟨_,(cmp.address off u v).mp a⟩
    (Facing.initial cmp off u v m) (p.alphabet h ⟨_,a⟩ u)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.right_frame (cmp₀ : Aligned L d f f') (h : Frame d p₀ f l₀) :
    Frame d p₀ f' l₀ := by
  have words : HasWords f' d := by
    refine ⟨fun _ _ _ p q => cmp₀.right.single p q,?_⟩
    intro i w p
    have m := cmp₀.right.domain p
    obtain ⟨_,q⟩ := (cmp₀.left.2 i m).exists
    obtain ⟨_,_,v,_⟩ := cmp₀.pair q p
    exact ⟨m,_,v⟩
  refine ⟨h.size,h.edges,h.tree,cmp₀.right,h.data,words,?_,?_,?_,?_,?_⟩
  · unfold Earlier
    rw [← cmp₀.links]
    exact h.prior
  · unfold Chains Meets
    rw [← cmp₀.links]
    exact h.chains
  · unfold Ancestral
    rw [← cmp₀.links]
    exact h.path
  · unfold Within Capacity
    rw [← cmp₀.links,← cmp₀.heights,← cmp₀.sizes]
    exact h.targets
  unfold Point Packet Exit Owned
  rw [← cmp₀.links,← cmp₀.heights,← cmp₀.sizes]
  exact h.points

#print axioms CoverStars.plain
#print axioms Aligned.right_frame

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
