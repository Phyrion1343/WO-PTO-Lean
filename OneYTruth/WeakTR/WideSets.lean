import OneYTruth.WeakTR.Wide

/-! Separation, induction and ordinal minimization in the ambient diagram universe with arbitrary fixed class parameters. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

omit [Nonempty R] in
theorem Wide.separate {P : Obj A → Prop} (d : Wide P) (x : Obj A) :
    ∃ y, ∀ z, mem z y ↔ mem z x ∧ P z := by
  obtain ⟨⟨g,j⟩,rfl⟩ := SetTree.points x
  have u : Term (one N R O).num id := .inl rfl
  have m : Defined B (one N R O) (fun i => SetTree.Link g i j ∧ P (node g i)) :=
    (Defined.arithmetic (Γ:=one N R O) s (SetTree.Def.edge A (Term.const g.rel) u (Term.const j))).and
      (d (SetTree.node_def _ g _ u).expr)
  obtain ⟨y,h⟩ := SetTree.box g (m.close s)
  refine ⟨y,fun z => (h _).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨l,v⟩,rfl⟩
    exact ⟨SetTree.mem_node.mpr ⟨i,l,rfl⟩,v⟩
  rintro ⟨l,v⟩
  obtain ⟨i,m,rfl⟩ := SetTree.mem_elem.mp l
  exact ⟨i,⟨m,v⟩,rfl⟩

omit [Nonempty R] [Nonempty O] in
theorem Wide.induct {P : Obj A → Prop} (d : Wide P)
    (k : ∀ x, (∀ y, mem y x → P y) → P x) : ∀ x, P x :=
  SetTree.induction (fun g => Defined.close (d
    (SetTree.node_def _ g id (show Term (one N R O).num id from .inl rfl)).expr) s) k

theorem Wide.strong {P : Obj A → Prop} (h : Wide P)
    (k : ∀ x, (∀ y, SetTree.Below y x → P y) → P x) : ∀ x, P x := by
  have d : Wide (fun x => P x ∧ ∀ y, SetTree.Below y x → P y) := by
    intro X Γ x a
    refine (h a).and (allObj s ?_)
    intro Y Δ π n y b
    exact (Defined.arithmetic s (b.below (a.comp (n.ground B)))).imp (h b)
  refine fun z => (Wide.induct s (P:=fun x => P x ∧ ∀ y, SetTree.Below y x → P y) d ?_ z).1
  intro x t
  have l (u) (m : SetTree.Below u x) : P u := by
    obtain ⟨y,r,e⟩ := (SetTree.below_iff _ _).mp m
    rcases e with rfl|v
    · exact (t _ r).1
    exact (t _ r).2 _ v
  exact ⟨k _ l,l⟩

omit [Nonempty R] in
theorem Wide.minimal {P : Obj A → Prop} (d : Wide P)
    (p : ∃ i, SetTree.Build.Ord i ∧ P i) :
    ∃ i, SetTree.Build.Ord i ∧ P i ∧ ∀ j, mem j i → ¬P j := by
  obtain ⟨i,o,t⟩ := p
  obtain ⟨j,h,m⟩ := ordinal_next o
  obtain ⟨b,k⟩ := Wide.separate s (P:=P) d j
  obtain ⟨z,a,v⟩ := SetTree.regular b ⟨_,(k _).mpr ⟨m.1,t⟩⟩
  obtain ⟨l,u⟩ := (k _).mp a
  exact ⟨z,member_ord h l,u,fun x w n => v _ w ((k _).mpr ⟨h.1 _ l _ w,n⟩)⟩

theorem Wide.select {P : Obj A → Prop} (d : Wide P) (e : ∃ x, L x ∧ P x) :
    ∃ x, Letters.Select P x := by
  let U (i : Obj A) := ∃ x, Letters.Read i x ∧ L x ∧ P x
  have k : Wide U := by
    intro X Γ i h
    refine exObj s ?_
    intro Y Δ π m x u
    exact (Defined.arithmetic s (Letters.read_def (h.comp (m.ground B)) u)).and
      ((Defined.arithmetic s (class_def u)).and (d u))
  obtain ⟨x,l,p⟩ := e
  obtain ⟨i,t⟩ := Letters.label l
  obtain ⟨r,_,⟨y,h,u,w⟩,v⟩ := Wide.minimal s (P:=U) k ⟨_,t.ord,_,t,l,p⟩
  exact ⟨y,u,w,r,h,fun _ m _ a b d => v _ m ⟨_,a,b,d⟩⟩

#print axioms Wide.select
end Inner

end OneY.WeakTR.Source
