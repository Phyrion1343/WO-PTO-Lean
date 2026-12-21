import OneYTruth.WeakTR.PortLockedSlices

/-! An archived nonroot uses the copied root internally. Its old stars are separate sealed slices. -/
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
theorem SimpleLetters.nonroot (p : SimpleLetters w) (v : Word (zero A) d w)
    (k : RealFirst w) (m : mem (triple a b x) w) (ne : x ≠ star A) :
    (∃ i, x = Addr i) ∨ ∃ t r, x = privateName t r := by
  rcases p _ _ ⟨_,_,m,(v.limits m).2.1,.inr rfl⟩ with h|h|h|⟨e,rfl⟩
  · exact .inl h
  · exact .inr h
  · exact (ne h).elim
  obtain ⟨_,l⟩ := k
  subst b
  exact (Outside.ne (.inr (.inr rfl)) _ (v.unique
    ⟨_,_,m,(v.limits m).2.1,.inr rfl⟩ l)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.covered (o : IsOrd b) (p : CoverStars t w f) (u : Word (zero A) d w)
    (v : Word (zero A) d z) (c : Narrow b w) (h : SimpleLetters w)
    (r : RealFirst w) (base₀ : StarBase w) (tr : Transport Eq D w z)
    (on₀ : OnLetters D w) (off : OffRoot D) : Reflects D t b f z := by
  intro m k x a
  obtain ⟨_,q,_,_,_,_,rfl,e,y⟩ := (p _).mp a
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj e
  have l := (u.limits q).2.1
  rcases y with ⟨rfl,rfl⟩|⟨n,rfl⟩
  · have j := base₀.left u q
    have e := c _ (.inr ⟨_,_,q,l,.inr rfl⟩)
    have m₀ : ∃ i, Address w m i := (base₀ m k q).elim (fun h => h.symm ▸ r) id
    obtain ⟨_,_,_,g,g'⟩ := m₀
    obtain ⟨_,m'⟩ := on₀ _ _ _ g
    have d₀ := Transport.send tr m' (show Address w _ _ from ⟨_,_,g,g'⟩)
    refine .inr (.inr (.inr ⟨_,rfl,member_ord (member_ord (e.ord o) l) j,
      .inl (e.down o ((e.ord o).1 _ l _ j)),e,j,?_,⟨_,d₀⟩,
      .inr (fun t => off m' (Address.unique v d₀ t))⟩))
    intro i t x
    have a₀ : AtPos z i (star A) := ⟨_,_,(Transport.off_part tr
      (Outside.ne (.inr (.inl rfl)))).mp ⟨q,t⟩⟩
    have pos := Le.up (.inl j) (t.2.ord (e.ord o)) t.1
    exact ⟨fun b => .inr ⟨pos,v.unique b a₀⟩,fun b => by
      obtain ⟨_,rfl⟩ := b.resolve_left (fun h => opposite (member_ord (t.2.ord (e.ord o)) pos) h.1 pos)
      exact a₀⟩
  rcases h.nonroot u r q n with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · obtain ⟨_,g⟩ := on₀ _ _ _ q
    exact .inl ⟨_,_,rfl,g,fun _ t => Transport.send tr g ⟨_,_,q,t⟩⟩
  exact .inr (.inl ⟨_,_,rfl,tr.spec.mpr ⟨_,_,_,q,rfl,rfl,.inr ⟨private_ne _ _,rfl⟩⟩⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.first_root (o : IsOrd b) (p : Sealed t (tag₁ A) r b f)
    (l : Le r b) (q : Address w (tag₁ A) (zero A))
    (h : Live w (zero A) r (tag₁ A) b) : Reflects D t b f w := by
  obtain ⟨_,_,u,v,j⟩ := p
  intro m k x a
  rcases (j _).mp a with a|a
  · obtain ⟨rfl,rfl,rfl⟩ := u.segment a
    exact .inr (.inr (.inl ⟨rfl,rfl,rfl,q⟩))
  obtain ⟨rfl,rfl,rfl⟩ := v.segment a
  exact .inr (.inr (.inr ⟨_,rfl,l.ord o,l,.inr rfl,h⟩))

#print axioms Reflects.covered
#print axioms Reflects.first_root

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
