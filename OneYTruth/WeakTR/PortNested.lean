import OneYTruth.WeakTR.PortRestriction

/-! Once a segment is cut at either end, further restrictions use its exact intersection with the live interval. This includes limits and empty restrictions. -/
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

variable {h : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.ext (p : Word a b f) (q : Word a b g)
    (eq : ∀ i u v x, Part f i u v x ↔ Part g i u v x) : f = g := by
  apply SetTree.ext
  intro z
  constructor
  · intro h
    obtain ⟨_,v,_,rfl,_,m,_⟩ := p.bounded _ h
    exact ((eq v _ _ _).mp ⟨h,m,.inr rfl⟩).1
  intro h
  obtain ⟨_,v,_,rfl,_,m,_⟩ := q.bounded _ h
  exact ((eq v _ _ _).mpr ⟨h,m,.inr rfl⟩).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.eq_of_inclusion (p : Word a b f) (q : Word a b g)
    (k : ∀ z, mem z f → mem z g) : f = g := by
  apply p.ext q
  intro i u v x
  refine ⟨fun t => ⟨k _ t.1,t.2⟩,fun t => ?_⟩
  obtain ⟨d,e,y,r⟩ := p.reads _ (q.span t)
  obtain ⟨rfl,rfl,rfl⟩ := q.single _ _ _ _ _ _ _ t ⟨k _ r.1,r.2⟩
  exact r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Restrict.unique (p : Restrict f d e g) (q : Restrict f d e h) : g = h :=
  SetTree.ext fun z => (p z).trans (q z).symm

theorem Restrict.nested (p : Word a b f) (q : Word d e g) (r : Word m k h)
    (v : Restrict f d e g) (w : Restrict g m k h) (d₀ : Le a d) (e₀ : Le e b)
    (u : Le d m) (l : Le k e) : Restrict f m k h := by
  obtain ⟨h',z,b'⟩ := restrict s p (d₀.chain u (r.order.ord r.finish)) r.order (l.chain e₀ p.finish)
  suffices h = h' from this.symm ▸ b'
  apply r.eq_of_inclusion z
  intro t t₀
  obtain ⟨_,_,_,rfl,_⟩ := r.bounded _ t₀
  obtain ⟨i,j,x,t⟩ := w.spec.mp t₀
  obtain ⟨i',j',y,f⟩ := v.spec.mp x
  exact b'.spec.mpr ⟨_,_,y,f.nested t u l r.finish ((p.limits y).2.2.ord p.finish)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem restrict_same (p : Word a b f) : Restrict f a b f := by
  intro z
  constructor
  · intro v
    obtain ⟨i,j,x,rfl,l,t,h⟩ := p.bounded _ v
    exact ⟨_,v,i,j,x,i,j,rfl,rfl,⟨.inr rfl,l,.inl rfl⟩,⟨.inr rfl,h,.inl rfl⟩,t⟩
  rintro ⟨w,m,i,j,x,u,v,rfl,rfl,t⟩
  obtain ⟨l,k,h⟩ := p.limits m
  have z : Intersection i j a b i j :=
    ⟨⟨.inr rfl,l,.inl rfl⟩,⟨.inr rfl,h,.inl rfl⟩,k⟩
  obtain ⟨rfl,rfl⟩ := t.single z p.finish
  exact m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.empty (p : Word d d f) : f = zero A :=
  (Word.eq_of_inclusion (empty_word p.finish) p (fun _ t => (SetTree.zero _ _ t).elim)).symm

#print axioms Restrict.nested
#print axioms restrict_same
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
