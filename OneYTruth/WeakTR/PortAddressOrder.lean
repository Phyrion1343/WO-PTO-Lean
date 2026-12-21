import OneYTruth.WeakTR.PortAddressesMap

/-! Order of the copies. A target before the cut remains fixed, and every other target is in a unique copy. -/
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

variable (r₀ : AddressMap x u a d g e h)
include r₀

omit [Nonempty R] in
theorem AddressMap.original (l : mem i u) : Image h (zero A) i i := by
  have n : Le (zero A) a := (at_zero r₀.count).symm
  rcases SetTree.Build.compare _ _ (member_ord r₀.ord r₀.first) (member_ord r₀.ord l) with p|p|p
  · exact (r₀.eq _ _ _).mpr ⟨n,l,.inr ⟨.inl p,r₀.initial s l⟩⟩
  · exact (r₀.eq _ _ _).mpr ⟨n,l,.inr ⟨.inr p,r₀.initial s l⟩⟩
  exact r₀.fixed n p

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.real (p : lookup g (pair k i) v) (q : Le x i) : Image h k i v :=
  (r₀.eq _ _ _).mpr ⟨(r₀.coordinates p).1,(r₀.coordinates p).2.1,.inr ⟨q,p⟩⟩

omit [Nonempty R] in
theorem AddressMap.origin (p : lookup g (pair k i) v) : Image h k i v := by
  rcases (r₀.coordinates p).2.2 with rfl|m
  · have l := (r₀.coordinates p).2.1
    obtain rfl := r₀.pos.domain.single p (r₀.initial s l)
    exact r₀.original s l
  exact r₀.real p m

omit [Nonempty R] in
theorem AddressMap.all (p : mem v e) : ∃ k i, Le k a ∧ mem i u ∧ Image h k i v := by
  obtain ⟨y,q⟩ := (r₀.pos.onto _).mp p
  obtain ⟨k,i,rfl,l,n,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain q)
  exact ⟨_,_,l,n,r₀.origin s q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.block (p : Image h k i v) (l : Le x i) : lookup g (pair k i) v := by
  obtain ⟨_,n,⟨q,_⟩|q⟩ := (r₀.eq _ _ _).mp p
  · exact (opposite (member_ord r₀.ord n) l q).elim
  exact q.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.block_unique (p : Image h k i v) (l : Le x i)
    (q : Image h k' j v) (n : Le x j) : k = k' ∧ i = j :=
  pair_split (r₀.pos.injective r₀.order (r₀.block p l) (r₀.block q n))

omit [Nonempty R] in
theorem AddressMap.before (p : Image h k i v) (q : Image h k' j w) (r : Le x j)
    (l : lowers k' j k i) : mem v w := by
  have n := r₀.block q r
  obtain ⟨_,m,⟨b,rfl⟩|⟨_,t⟩⟩ := (r₀.eq _ _ _).mp p
  · apply (r₀.lt (r₀.initial s m) n).mpr
    rcases at_zero ((r₀.coordinates n).1.ord r₀.count) with e|e
    · exact .inr ⟨e,r.down (member_ord r₀.ord (r₀.coordinates n).2.1) b⟩
    exact .inl e
  exact (r₀.lt t n).mpr l

omit [Nonempty R] in
theorem AddressMap.increasing (p : Image h k i v) (q : Image h k j w)
    (l : mem i j) : mem v w := by
  obtain ⟨a',m,⟨r,rfl⟩|⟨r,_⟩⟩ := (r₀.eq _ _ _).mp q
  · have t := r₀.fixed a' ((member_ord r₀.ord r₀.first).1 _ r _ l)
    exact r₀.single _ t p ▸ l
  exact r₀.before s p q r (.inr ⟨rfl,l⟩)

#print axioms AddressMap.increasing
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
