import OneYTruth.WeakTR.PortShort

/-! Truncation at a leaf of the active suffix, with a possible delta to its physical parent. -/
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

variable (sf : Suffix D u d e) (last₀ : D i z) (o : IsOrd d)
include sf last₀ o

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.last (t : Register.Later z e) : Register.Later i d := by
  refine ⟨(sf.into last₀).1,?_⟩
  intro j m
  obtain ⟨_,v⟩ := sf.total _ m
  rcases t.2 _ (sf.into v).2 with k|k
  · exact .inl ((sf.lt v last₀).mpr k)
  subst z
  exact .inr (sf.injective o v last₀)

omit [Nonempty N] [Nonempty R] in
theorem Suffix.shorter (w : IsOrd e) : Suffix (Short D i) u i z := by
  refine ⟨short_low s sf.low i,Short.single sf.single _,fun a =>
    ⟨a.1,(sf.lt a.2 last₀).mp a.1⟩,?_,fun p => sf.lower p.2,?_,fun a b => sf.lt a.2 b.2⟩
  · intro j m
    obtain ⟨v,p⟩ := sf.total _ (o.1 _ (sf.into last₀).1 _ m)
    exact ⟨v,m,p⟩
  intro v m
  rcases sf.cover v (w.1 _ (sf.into last₀).2 _ m) with n|⟨_,n⟩
  · exact .inl n
  exact .inr ⟨_,(sf.lt n last₀).mpr m,n⟩

variable (pack : Parcel D v d p₀ f l₀ e p₁ f' l₁)
include pack

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Parcel.lookup_at (m : D j w) (b : mem v u) :
    lookup p₁ z w ↔ lookup p₀ i j := by
  rw [pack.parent last₀]
  refine ⟨?_,fun t => .inr ⟨_,t,m⟩⟩
  rintro (⟨_,rfl⟩|⟨_,k,p⟩)
  · exact (sf.lower m b).elim
  exact sf.injective o p m ▸ k

omit o in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Parcel.outer (n : mem w u) (b : w ≠ v) : ¬ lookup p₁ z w := by
  intro h
  rcases (pack.parent last₀).mp h with ⟨_,p⟩|⟨_,_,p⟩
  · exact b p
  exact sf.lower p n

omit o in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Parcel.bare (h : Bare e p₁ l₁ z) (b : Frame d p₀ f l₀)
    (r : Frame e p₁ f' l₁) (t : ∀ j w, D j w → Trace (lookup p₀) i j → Trace (lookup p₁) z w) :
    Bare d p₀ l₀ i := by
  refine ⟨sf.last last₀ b.tree.ord h.1,?_⟩
  intro j p
  obtain ⟨w,m⟩ := sf.total _ (p.inside (sf.into last₀).1 b.tree.inside)
  obtain ⟨_,k,l⟩ := b.mark (sf.into m).1
  have eq := MarkAt.unique r.data.single ⟨_,pack.label m l⟩ (h.2 _ (t j w m p))
  exact eq ▸ (show MarkAt l₀ j _ from ⟨k,l⟩)

omit o in
theorem Parcel.up (b : Frame d p₀ f l₀) (r : Frame e p₁ f' l₁)
    (m : D j w) (t : Trace (lookup p₀) i j) : Trace (lookup p₁) z w := by
  refine t.lift s (D:=D) b.tree.inside (sf.into last₀).1 b.tree.low sf.low r.tree.low
    sf.single last₀ m ?_
  intro x y z n k _ _ l
  obtain ⟨_,p⟩ := sf.total y (b.tree.inside _ _ n k)
  exact ⟨_,p,.edge ((pack.parent l).mpr (.inr ⟨_,k,p⟩))⟩

#print axioms Parcel.up
#print axioms Parcel.bare

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
