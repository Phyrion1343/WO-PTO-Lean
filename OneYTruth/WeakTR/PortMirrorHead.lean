import OneYTruth.WeakTR.PortMirrorStarCall

/-! Root of the new full issue. Use the old names up to the new cut and stars above it. -/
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
theorem RealFirst.guards (h : RealFirst w) (p : Word (zero A) c w)
    (t : Initial w) : Guards w := by
  refine ⟨t,?_⟩
  intro i m k a b r
  rcases at_zero (member_ord ((p.limits r.1).2.2.ord p.finish) (p.limits r.1).2.1) with l|l
  · subst m
    obtain ⟨_,q⟩ := h
    exact (private_ne _ _ _ (p.unique ⟨_,_,r.1,z_one A,
      first_le ((p.limits r.1).2.2.ord p.finish) (p.limits r.1).2.1⟩ q)).elim
  exact l

theorem Sealed.bind_root (width : WordAt base m a base) (p : Sealed lib m a base w)
    (len : Word (zero A) base w) (l : Bind K m w h y)
    (d₀ : Word (zero A) d h) (n : Le m d) :
    Word (zero A) base y ∧ ∃ f g, Restrict h (zero A) m f ∧
      Uniform m base (privateName lib a) g ∧ Join f g y := by
  obtain ⟨_,g,head₀,tail,j⟩ := p
  have e := empty_word (member_ord width.left width.2.1)
  have u : Front (zero A) (zero A) := by
    refine ⟨e,?_⟩
    rintro _ _ ⟨_,_,b,_⟩
    exact (SetTree.zero _ _ b).elim
  have win : Window m w (zero A) (zero A) g :=
    ⟨width.2.1,u,⟨_,tail.1,Uniform.priv tail⟩,_,head₀,_,_,restrict_same head₀.1,
      Join.emptyLeft _,j⟩
  have fix : Transport Eq K (zero A) (zero A) := by
    intro a
    exact iff_of_false (SetTree.zero _ _) (fun ⟨_,q,_⟩ => SetTree.zero _ _ q)
  obtain ⟨_,v,r⟩ := restrict s d₀ (.inr rfl) head₀.1.order n
  obtain ⟨_,k,z⟩ := join s v tail.1
  obtain rfl := l.unique s len (.inr ⟨_,_,_,_,win,fix,_,_,r,Join.emptyLeft _,z⟩)
  exact ⟨k,_,_,r,tail,z⟩

theorem Mirrored.new_root (width : WordAt base m a base)
    (rel : Reflects D lib base h h') (seg : OldSegment base h' v m k)
    (x : Word (zero A) d h) (x' : Word (zero A) d h') (n : Le a d)
    (ak : Le a k) (av : Le a v)
    (p : Sealed lib m a base w) (len : Word (zero A) base w)
    (l : Bind K m w h y) (lock : Locked base w') (b : Splice h' w' a base z) :
    Word (zero A) base y ∧ Word (zero A) base z ∧ Reflects D lib base y z := by
  have ma := width.2.2.1
  have mn := ma.chain n x.finish
  have live := seg.2.2.2
  have same (i) (p : InPort i m) (x) : AtPos z i x ↔ AtPos h' i x :=
    b.low x' lock.1 n ⟨p.1,Le.chain p.2 ma (n.ord x'.finish)⟩
  have h₀ := same _ ⟨live.1,.inr rfl⟩
  have l₀ : Live z (zero A) a m base := by
    refine ⟨live.1,spliced_names b x' lock n (first_le width.left live.1) ?_,
      live.2.2.1.imp (fun _ a => (h₀ _).mpr a),
      live.2.2.2.imp id (fun p a => p ((h₀ _).mp a))⟩
    intro i t
    exact (live.2.1 _ (between (seg.2.2.1.ord width.1) (.inr rfl) ak t) _).mpr
      (.inl ⟨t.2.chain av seg.1,rfl⟩)
  obtain ⟨v₀,_,_,cut,t,join⟩ := p.bind_root s width len l x mn
  refine ⟨v₀,b.ends s x' lock.1 n width.2.2.2.1,Reflects.join ?_
    (Reflects.segment t ⟨width.pivot,width.2.2.2.1,.inr rfl,l₀⟩) join⟩
  obtain ⟨_,_,q,_,j⟩ := b
  exact Reflects.lower rel x x' width.1 n ma live.2.2.1 cut q
    (fun _ a => (j _).mpr (.inl a)) same (fun e => (SetTree.irrefl _ e).elim)

#print axioms Mirrored.new_root

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
