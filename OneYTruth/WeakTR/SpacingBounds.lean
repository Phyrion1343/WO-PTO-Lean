import OneYTruth.WeakTR.Spacing

/-! Closed domains supply ordinal bounds even when the length of a chain of smaller spacings is nonstandard. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Spacing
variable {D T U' : Obj A} {op : Class₂ A}

structure Scale (T : Obj A) (op : Class₂ A) : Prop where
  wide : WRel op
  ord : IsOrd T
  eq : ∀ i, mem i T → ∀ x y, op i (pair x y) ↔ Next op i x y

def Total (op : Class₂ A) (i : Obj A) :=
  ∀ x, IsOrd x → ∃ y, op i (pair x y)

theorem create (o : IsOrd T) : ∃ op, Scale T op := by
  obtain ⟨op,k,a⟩ := recursion s (F:=step) (low s A) o
  exact ⟨op,k,o,fun i l x y => (a _ l _).trans (restrict op i x y)⟩

variable (c : Scale T op)
include c

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem given {X : Type} {Γ : Ctx N R O X} :
    Family B Γ (fun _ => op) :=
  fun _ a b => c.wide a b

theorem bound (l : mem i T) (x : Obj A) (u : IsOrd x)
    (prev : ∀ j, mem j i → Total op j) :
    ∃ y, IsOrd y ∧ mem x y ∧ ClosedAt op i y := by
  let J (a v : Obj A) := ∃ j z, a = pair j z ∧ op j (pair z v)
  have d : WRel J := by
    intro X Γ a v p q
    refine exObj s ?_
    intro Y Δ π m j b
    refine exObj s ?_
    intro Z Θ ρ n z t
    let r := b.comp (n.ground B)
    let e := (m.trans n).ground B
    exact (Defined.arithmetic s ((p.comp e).eq (r.pair t))).and (c.wide r (t.pair (q.comp e)))
  obtain ⟨b,h,m,k⟩ := hull s (J:=J) d (SetTree.double i x)
  obtain ⟨y,o,_,e⟩ := height s h
  have a := h.trans _ m _ ((SetTree.mem_double _ _ _).mpr (.inl rfl))
  have v := h.trans _ m _ ((SetTree.mem_double _ _ _).mpr (.inr rfl))
  refine ⟨y,o,(e _).mpr ⟨v,u⟩,?_⟩
  intro j p z q
  have r := h.pair (h.trans _ a _ p) ((e z).mp q).1
  obtain ⟨w,t⟩ := prev _ p z ((e z).mp q).2
  obtain ⟨w,n,j',z',eq,g⟩ := k _ r ⟨w,j,z,rfl,t⟩
  obtain ⟨rfl,rfl⟩ := pair_split eq
  exact ⟨w,(e _).mpr ⟨n,((c.eq _ (c.ord.1 _ l _ p) _ _).mp g).1⟩,g⟩

theorem total (l : mem i T) : Total op i := by
  let P (i : Obj A) := mem i T → Total op i
  have d : Wide P := by
    intro X Γ i h
    refine (Defined.arithmetic s (h.mem (.const _ _))).imp (allObj s ?_)
    intro Y Δ π m x a
    refine (Defined.arithmetic s a.ordinal).imp (exObj s ?_)
    intro Z Θ ρ n y b
    exact c.wide (h.comp ((m.trans n).ground B)) ((a.comp (n.ground B)).pair b)
  refine Wide.induct s (P:=P) d ?_ i l
  intro j t p x o
  let Q (y : Obj A) := mem x y ∧ ClosedAt op j y
  have q : Wide Q := by
    intro X Γ y h
    exact (Defined.arithmetic s ((Expr.const _ _).mem h)).and
      (closed_def s (G:=fun _ => op) (given c) (.const _ j) h)
  obtain ⟨y,a,⟨b,e⟩,k⟩ := Wide.minimal s (P:=Q) q
    (bound s c p x o (fun k r => t k r (c.ord.1 _ p _ r)))
  exact ⟨y,(c.eq _ p _ _).mpr ⟨a,b,e,fun z r v w => k z r ⟨v,w⟩⟩⟩

#print axioms total
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
