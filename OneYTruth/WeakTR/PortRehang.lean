import OneYTruth.WeakTR.PortRelabel

/-! §3.2, (7). The old copy k of the shortened diagram goes to copy k+1 of the actual successor. Zero is the column of the unique locked root. -/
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

def Hang (g g' y z : Obj A) :=
  ∃ k k' i, Register.Later k k' ∧ lookup g' (pair k i) y ∧ lookup g (pair k' i) z

theorem hang_def (g g' : Obj A) : WRel (Hang g g') := by
  intro X Γ y z a b
  refine exObj s ?_
  intro Y Δ π m k v
  refine exObj s ?_
  intro Z Θ ρ n k' w
  refine exObj s ?_
  intro U Λ τ o i t
  let r := (m.trans (n.trans o)).ground B
  let k₀ := v.comp ((n.trans o).ground B)
  let k₁ := w.comp (o.ground B)
  exact (Register.later_def s k₀ k₁).and (Defined.arithmetic s
    (((Expr.const _ g').entry (k₀.pair t) (a.comp r)).and
      ((Expr.const _ g).entry (k₁.pair t) (b.comp r))))


structure Rehang (u a a' b b' g g' e e' h h' : Obj A) : Prop where
  large : AddressMap (zero A) u a b g e h
  small : AddressMap (zero A) u a' b' g' e' h'
  step : Register.Later a' a

variable (p₀' : Rehang u a a' b b' g g' e e' h h')
include p₀'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.single : Single (Hang g g') := by
  rintro v y z ⟨i,j,x,l,k,m⟩ ⟨i',j',x',l',k',m'⟩
  obtain ⟨rfl,rfl⟩ := pair_split (p₀'.small.pos.injective p₀'.small.order k k')
  obtain rfl := later_same l l' ((p₀'.large.coordinates m).1.ord p₀'.large.count)
    ((p₀'.large.coordinates m').1.ord p₀'.large.count)
  exact p₀'.large.pos.domain.single m m'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.advance (l : Le k a') :
    ∃ k', Register.Later k k' ∧ Le k' a := by
  obtain ⟨_,h,m⟩ := Register.next_index (l.up (omega_ord _) p₀'.small.copies)
  exact ⟨_,h,(later_le h p₀'.step (member_ord (omega_ord _) m) p₀'.large.count).mpr l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.total (p : mem y e') : ∃ z, Hang g g' y z ∧ mem z e := by
  obtain ⟨_,v⟩ := (p₀'.small.pos.onto _).mp p
  obtain ⟨_,_,rfl,l,m,_⟩ := (p₀'.small.tiles _).mp (p₀'.small.pos.domain.domain v)
  obtain ⟨_,r,k⟩ := p₀'.advance l
  obtain ⟨_,w,n⟩ := p₀'.large.total k m (.inr (at_zero (member_ord p₀'.large.ord m)).symm)
  exact ⟨_,⟨_,_,_,r,v,w⟩,n⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.via (l : Register.Later k k') (c : Le k' a) :
    RenameVia (Image h k') (Image h' k) (Hang g g') := by
  intro i v p
  have m := ((p₀'.large.eq _ _ _).mp p).2.1
  have z : Le (zero A) i := (at_zero (member_ord p₀'.large.ord m)).symm
  have y := (later_le l p₀'.step (c.ord p₀'.large.count) p₀'.large.count).mp c
  obtain ⟨_,q⟩ := p₀'.small.full y m
  exact ⟨_,q,_,_,_,l,p₀'.small.block q z,p₀'.large.block p z⟩

omit [Nonempty R] in
theorem Rehang.boundary (y₀ : mem y e) :
    mem y u ∨ ∃ z, Hang g g' z y := by
  obtain ⟨_,v⟩ := (p₀'.large.pos.onto _).mp y₀
  obtain ⟨k,i,rfl,l,m,_⟩ := (p₀'.large.tiles _).mp (p₀'.large.pos.domain.domain v)
  rcases at_zero (l.ord p₀'.large.count) with rfl|n
  · obtain rfl := p₀'.large.pos.domain.single v (p₀'.large.initial s m)
    exact .inl m
  obtain ⟨_,r⟩ := precedes (l.up (omega_ord _) p₀'.large.copies) n
  have t := (later_le r p₀'.step (l.ord p₀'.large.count) p₀'.large.count).mp l
  obtain ⟨_,w,_⟩ := p₀'.small.total t m (.inr (at_zero (member_ord p₀'.large.ord m)).symm)
  exact .inr ⟨_,_,_,_,r,w,v⟩

#print axioms Rehang.via
#print axioms Rehang.boundary
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
