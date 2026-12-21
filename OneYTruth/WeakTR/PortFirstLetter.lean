import OneYTruth.WeakTR.PortJoint

/-! The first address of a new template word comes from its own forest or the actual first address of the caller. -/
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


def RealFirst (w : Obj A) := ∃ y, Address w (tag₁ A) y
def CommonRoot (f w : Obj A) := ∀ i z, lookup f i z → z = w ∨ RealFirst z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RealFirst.transport (q : RealFirst w) (_p : Word (zero A) c w)
    (a : OnLetters K w) (t : Transport Eq K w z) : RealFirst z := by
  obtain ⟨x,b,e,u⟩ := q
  obtain ⟨y,l⟩ := a _ _ _ u.1
  exact ⟨_,b,e,t.spec.mpr ⟨_,_,_,u.1,rfl,rfl,.inl ⟨_,_,rfl,rfl,l⟩⟩,u.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Front.first (h : Front r f) (n : mem (zero A) r) : RealFirst f := by
  obtain ⟨_,l⟩ := h.1.find (i:=tag₁ A) ⟨z_one _,first_le h.1.finish n⟩
  obtain ⟨_,rfl⟩ := h.2 _ _ l
  exact ⟨_,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plain.realFirst (q : Plain w) : RealFirst w := by
  obtain ⟨_,_,_,n,t,_,j⟩ := q
  obtain ⟨_,l⟩ := t.first n
  exact ⟨_,j.read.mpr (.inl l)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bind.realFirst (p : Bind D a w h z) (l : OnLetters D w)
    (q : Word (zero A) c w) (n : Word (zero A) b h)
    (u : Le a b) (v : RealFirst h) : RealFirst z := by
  rcases p with ⟨g,k⟩|⟨r,_,_,_,g,t,j⟩
  · exact g.realFirst.transport q l k
  rcases at_zero (member_ord (u.ord n.finish) g.1) with rfl|m
  · obtain ⟨_,x⟩ := v
    exact ⟨_,(j.read n u).mpr (.inl (.inr ⟨⟨z_one _,first_le (u.ord n.finish) g.1⟩,x⟩))⟩
  obtain ⟨_,x⟩ := (g.2.1.first m).transport g.2.1.1 (g.internal l) t
  exact ⟨_,(j.read n u).mpr (.inl (.inl x))⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CommonRoot.at_link (p : CommonRoot f w)
    (n : lookup f i z) : z = w ∨ ∃ x, Link f (tag₁ A) i x :=
  (p _ _ n).imp id (fun ⟨_,q⟩ => ⟨_,_,n,q⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Direct.common (p : Direct w (Diagram d p₀ f l₀)) : CommonRoot f w := by
  obtain ⟨_,_,_,_,e,h,_,k,m⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
  intro i z q
  by_cases a : i = zero A
  · subst i
    exact .inl (h.full.single q k)
  obtain ⟨_,v⟩ := m _ (h.full.domain q) a
  exact .inr ⟨_,(Link.address h.words q).mp v⟩

#print axioms Bind.realFirst

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
