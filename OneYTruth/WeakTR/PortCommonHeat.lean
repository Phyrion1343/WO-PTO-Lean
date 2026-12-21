import OneYTruth.WeakTR.PortCommon

/-! The first positive address survives height insertion, even at limit capacities. -/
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
theorem RealFirst.heat (p : RealFirst w) (q : Word (zero A) a w)
    (r : Transport (Raise c g t) D w z) (l : OnLetters D w)
    (k : Heating c a u g t b d e) : RealFirst z := by
  obtain ⟨_,_,_,m,v,h⟩ := p
  obtain rfl := ((SetTree.successor _ _ _).mp v).resolve_left (SetTree.zero _ _)
  obtain ⟨_,i⟩ := l _ _ _ m
  obtain ⟨_,_,f,j⟩ := k.full k.pivot.2 (.inr rfl)
  have a₀ := k.embeds (.inr ⟨_,f,j⟩)
  obtain ⟨_,y,n⟩ := a₀.full _ (q.limits m).2.2
  have o := n.ord a₀.finish
  have z₀ := a₀.lt (q.limits m).2.2 a₀.start y (q.limits m).2.1
  exact ⟨_,_,_,r.spec.mpr ⟨_,_,_,m,a₀.start,y,.inl ⟨_,_,rfl,rfl,i⟩⟩,z_one _,first_le o z₀⟩

variable (base₀ : CommonRoot f w) (nr : NoReal w) (frm : Frame d p₀ f l₀)
include base₀ nr frm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem copied_common (r₀ : AddressMap x u a b g e h)
    (n : Le k a) (l : mem i u) (q : lookup f i v) (p : Transport Eq (Image h k) v z) :
    z = w ∨ RealFirst z := by
  obtain ⟨_,_,u⟩ := frm.words.2 _ _ q
  refine nr.copy (base₀ _ _ q) u ?_ p
  intro a b y m
  exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
    ⟨_,q,_,_,m,(u.limits m).2.1,.inr rfl⟩).2)

theorem HotColumn.common (fire : Firing d p₀ f l₀ u x c)
    (r₀ : AddressMap x u a b g e h) (n : Le k a) (l : mem i u)
    (y : HotColumn f l₀ c h x k i z) : z = w ∨ RealFirst z := by
  rcases y with ⟨_,p⟩|⟨_,⟨_,_,_,_,_,_,p,q⟩|⟨_,_,q,⟨v,t⟩|⟨_,t⟩⟩⟩
  · exact base₀ _ _ p
  · have pos := p.le.down p.ord ((fire.payment frm).pos frm.words).1
    exact .inr ⟨_,_,_,(q _).mpr rfl,z_one _,first_le p.ord pos⟩
  · obtain ⟨_,_,_,_,_,_,_,m,_,j,r⟩ := t
    have i₀ := frm.full.domain q
    have y := v.height s frm fire i₀ ⟨_,q,m⟩
    obtain ⟨_,a⟩ := m.find (i:=c) y
    obtain ⟨_,rfl⟩ := v.real frm fire i₀ q _ _ a (.inr rfl)
    refine .inr ((frm.realFirst s q ⟨_,q,a⟩).heat m r ?_ ((heating_iff s).mp j))
    intro a b x h
    exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
      ⟨_,q,_,_,h,(m.limits h).2.1,.inr rfl⟩).2)
  exact copied_common base₀ nr frm r₀ n l q t

#print axioms HotColumn.common

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
