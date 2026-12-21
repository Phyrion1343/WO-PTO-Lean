import OneYTruth.WeakTR.PortClosure

/-! Internal order types used in §§2.3 and 3.1. Endpoints and the resulting isomorphism are real coded in the model. -/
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

abbrev lookup (g i v : Obj A) := Graph.Entry (SetTree.V A) g i v

structure Ordered (d : Obj A) (J : Class₂ A) : Prop where
  low : WRel J
  irr : ∀ x, mem x d → ¬J x x
  cmp : ∀ x y, mem x d → mem y d → J x y ∨ x = y ∨ J y x
  trans : ∀ x y z, mem x d → mem y d → mem z d → J x y → J y z → J x z
  least : ∀ a, (∀ z, mem z a → mem z d) → (∃ z, mem z a) →
    ∃ z, mem z a ∧ ∀ y, mem y a → ¬J y z

structure Positions (d : Obj A) (J : Class₂ A) (g t : Obj A) : Prop where
  domain : Graph.OnDomain (SetTree.V A) g d
  onto : Graph.Onto (SetTree.V A) g t
  predecessors : ∀ x i, lookup g x i → ∀ j,
    mem j i ↔ ∃ y, mem y d ∧ J y x ∧ lookup g y j

theorem Ordered.positions (o : Ordered d J) : ∃ g t, Positions d J g t := by
  obtain ⟨r,k⟩ := table s (J:=J) o.low d d
  have m : SetRank.Min (SetTree.V A) d r := by
    intro a h p
    obtain ⟨z,l,u⟩ := o.least a h p
    exact ⟨z,l,fun y b q => u y b ((k _ _).mp q).2.2⟩
  obtain ⟨g,t,f,u,e⟩ := SetTree.collapse_graph m
  refine ⟨g,t,f,u,?_⟩
  intro x i q j
  refine (e _ _ q j).trans (exists_congr fun y => ?_)
  rw [k]
  exact ⟨fun ⟨v,⟨_,_,p⟩,l⟩ => ⟨v,p,l⟩,fun ⟨v,p,l⟩ => ⟨v,⟨v,f.domain q,p⟩,l⟩⟩

namespace Positions
variable (o : Ordered d J) (r : Positions d J g t)
include r
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem at_point (l : mem x d) : ∃ i, lookup g x i ∧ mem i t := by
  obtain ⟨i,u,_⟩ := r.domain.2 _ l
  exact ⟨i,u,(r.onto _).mpr ⟨_,u⟩⟩

include o
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem transitive (p : lookup g x i) : SetTree.Build.Trans i := by
  intro j a k b
  obtain ⟨y,v,l,h⟩ := (r.predecessors _ _ p _).mp a
  obtain ⟨z,w,m,u⟩ := (r.predecessors _ _ h _).mp b
  exact (r.predecessors _ _ p _).mpr ⟨z,w,o.trans _ _ _ w v (r.domain.domain p) m l,u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ordinal : IsOrd t := by
  constructor
  · intro i l j m
    obtain ⟨x,h⟩ := (r.onto _).mp l
    obtain ⟨y,_,_,v⟩ := (r.predecessors _ _ h _).mp m
    exact (r.onto _).mpr ⟨_,v⟩
  intro i l
  obtain ⟨x,h⟩ := (r.onto _).mp l
  exact r.transitive o h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem injective (p : lookup g x i) (q : lookup g y i) : x = y := by
  have a := r.domain.domain p
  have b := r.domain.domain q
  rcases o.cmp _ _ a b with l|l|l
  · exact (SetTree.irrefl _ ((r.predecessors _ _ q _).mpr ⟨x,a,l,p⟩)).elim
  · exact l
  exact (SetTree.irrefl _ ((r.predecessors _ _ p _).mpr ⟨y,b,l,q⟩)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem lt (p : lookup g x i) (q : lookup g y j) : mem i j ↔ J x y := by
  rw [r.predecessors _ _ q]
  refine ⟨?_,fun h => ⟨x,r.domain.domain p,h,p⟩⟩
  rintro ⟨z,_,l,v⟩
  rwa [r.injective o p v]
end Positions

#print axioms Ordered.positions
#print axioms Positions.ordinal
#print axioms Positions.lt
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
