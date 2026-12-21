import OneYTruth.WeakTR.CountableHull

/-! Present an arbitrary internal ordinal by a real order. Equal nodes are identified by their least natural-number representative. -/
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

structure Listing (a : Obj A) where
  g : SetTree.Diagram A
  dom : R
  lt : R
  wo : InternalWO B dom lt
  eq : ∀ i j, before B lt i j ↔ mem (node g i) (node g j)
  onto : ∀ x, mem x a ↔ ∃ i, B.mem i dom ∧ node g i = x

theorem listing (o : SetTree.Build.Ord a) : Nonempty (Listing a) := by
  obtain ⟨⟨g,k⟩,rfl⟩ := SetTree.points a
  let u := node g k
  let P (i : N) := mem (node g i) u ∧ ∀ j, B.test lessIndex j i → node g j ≠ node g i
  have d : Defined B (one N R O) P := by
    have a : Term (one N R O).num id := .inl rfl
    have b := (SetTree.node_def (ground B (one N R O)) g id a).expr
    refine (Defined.arithmetic s (b.mem (.const _ u))).and (Defined.allN ?_)
    intro Y Δ π m j h
    exact (Defined.test _ h (m.num a)).imp
      (Defined.arithmetic s ((SetTree.node_def _ g _ h).expr.eq (b.comp (m.ground B)))).neg
  obtain ⟨D,t⟩ := d.close s
  have p (i) : B.mem i D ↔ P i := Iff.of_eq (congrFun t i)
  have e (i j) (r : B.mem i D) (l : B.mem j D) (v : node g i = node g j) : i = j :=
    A.linear.trichotomous i j (fun h => ((p j).mp l).2 i h v)
      (fun h => ((p i).mp r).2 j h v.symm)
  let Q (i j : N) := mem (node g i) (node g j)
  have q : Binary B Q := by
    intro X Γ i j a b
    exact Defined.arithmetic s ((SetTree.node_def _ g _ a).expr.mem (SetTree.node_def _ g _ b).expr)
  obtain ⟨L,l⟩ := encode s A (p:=Q) q
  refine ⟨g,D,L,⟨?_,?_⟩,l,?_⟩
  · intro i h
    refine ⟨fun t => SetTree.irrefl _ ((l _ _).mp t),fun j r => ⟨?_,?_⟩⟩
    · rcases SetTree.Build.compare _ _ (member_ord o ((p _).mp h).1)
          (member_ord o ((p _).mp r).1) with b|b|b
      · exact .inr (.inl ((l _ _).mpr b))
      · exact .inl ((s.eq _ _).mpr (e _ _ h r b))
      exact .inr (.inr ((l _ _).mpr b))
    intro k w b c
    exact (l _ _).mpr ((member_ord o ((p _).mp w).1).1 _ ((l _ _).mp c) _ ((l _ _).mp b))
  · rintro T ⟨i,h,b⟩
    let H (x : Obj A) := ∃ i, B.mem i D ∧ B.mem i T ∧ node g i = x
    have r : Wide H := by
      intro X Γ x a
      refine Defined.exN ?_
      intro Y Δ π m j v
      exact (Defined.mem v (Term.const D)).and ((Defined.mem v (Term.const T)).and
        (Defined.arithmetic s ((SetTree.node_def _ g _ v).expr.eq (a.comp (m.ground B)))))
    obtain ⟨_,_,⟨j,c,w,rfl⟩,b⟩ := Wide.minimal s (P:=H) r
      ⟨_,member_ord o ((p _).mp h).1,i,h,b,rfl⟩
    exact ⟨j,c,w,fun k d t u => b _ ((l _ _).mp u) ⟨k,d,t,rfl⟩⟩
  intro x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := SetTree.mem_node.mp h
    have t : Defined B (one N R O) (fun j => node g j = node g i) :=
      Defined.arithmetic s ((SetTree.node_def (ground B (one N R O)) g id (.inl rfl)).expr.eq (.const _ _))
    obtain ⟨j,w,r⟩ := Readback.minima A.model A.nat_induct _ (t.close s) ⟨i,rfl⟩
    exact ⟨j,(p _).mpr ⟨w.symm ▸ h,fun k a b => r k a (b.trans w)⟩,w⟩
  rintro ⟨i,h,rfl⟩
  exact ((p _).mp h).1

#print axioms listing
end Countable
end Inner

end OneY.WeakTR.Source
