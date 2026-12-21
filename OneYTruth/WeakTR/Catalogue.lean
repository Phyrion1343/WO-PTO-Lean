import OneYTruth.WeakTR.WideCodes

/-! Collect a transitive class from a partial enumeration. Class parameters are allowed in the test for being a name. -/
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

def WPredicate (P : N → Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {i : X → N} {x : X → Obj A},
    Term Γ.num i → Shown B Γ x → Defined B Γ (fun y => P (i y) (x y))

structure Catalogue (A : Numbers B) where
  read : N → Obj A → Prop
  test : WPredicate read
  single : ∀ {i x y}, read i x → read i y → x = y
  down : ∀ {i x y}, read i x → mem y x → ∃ j, read j y

namespace Catalogue
variable (C : Catalogue A)
def edge (i j : N) := ∃ x y, C.read i x ∧ C.read j y ∧ mem x y

theorem edge_def : Binary B C.edge := by
  intro X Γ i j a b
  refine exObj s ?_
  intro Y Δ π m x k
  refine exObj s ?_
  intro Z Θ ρ n y l
  exact (C.test ((m.trans n).num a) (k.comp (n.ground B))).and
    ((C.test ((m.trans n).num b) l).and (Defined.arithmetic s ((k.comp (n.ground B)).mem l)))

omit [Nonempty R] in
theorem ind : Induct B.sets C.edge := by
  rintro P ⟨u,rfl⟩ h
  let Q (x : Obj A) := ∀ i, C.read i x → B.read u i
  have d : Wide Q := by
    intro X Γ x l
    refine Defined.allN ?_
    intro Y Δ π m i a
    exact (C.test a (l.comp (m.ground B))).imp (Defined.arithmetic s (SetTree.Def.mem A a (Term.const (asReal B u))))
  have r : ∀ x, Q x := by
    refine Wide.induct s (P := Q) d ?_
    intro x s i t
    apply h
    rintro j ⟨y,z,l,k,e⟩
    obtain rfl := C.single k t
    exact s _ e _ l
  intro i
  apply h
  rintro j ⟨x,y,a,_,_⟩
  exact r _ _ a

theorem graph : ∃ g : SetTree.Diagram A, ∀ i j, SetTree.Link g i j ↔ C.edge i j := by
  obtain ⟨r,k⟩ := encode s A (p:=C.edge) (C.edge_def s)
  have e : SetTree.Edge A (asReal B r) = C.edge :=
    funext fun i => funext fun j => propext ((before_iff A r i j).symm.trans (k i j))
  exact ⟨⟨_,e.symm ▸ C.ind s⟩,fun i j => Iff.of_eq (congrFun (congrFun e i) j)⟩

theorem agree {g : SetTree.Diagram A} (e : ∀ i j, SetTree.Link g i j ↔ C.edge i j) :
    ∀ i x, C.read i x → node g i = x := by
  let P (i : N) := ∀ x, C.read i x → node g i = x
  have d : Defined B (one N R O) P := by
    refine allObj s ?_
    intro Y Δ π m x a
    exact (C.test (m.num (show Term (one N R O).num id from .inl rfl)) a).imp
      (Defined.arithmetic s ((SetTree.node_def _ g _ (m.num (show Term (one N R O).num id from .inl rfl))).expr.eq a))
  refine g.ind _ (d.close s) ?_
  intro i t x l
  apply SetTree.ext
  intro y
  rw [SetTree.mem_node]
  constructor
  · rintro ⟨j,m,rfl⟩
    obtain ⟨u,z,a,k,w⟩ := (e _ _).mp m
    obtain rfl := C.single k l
    rw [t _ m u a]
    exact w
  intro m
  obtain ⟨j,k⟩ := C.down l m
  have z := (e _ _).mpr ⟨_,_,k,l,m⟩
  exact ⟨_,z,t _ z _ k⟩

theorem collect : ∃ t, ∀ x, mem x t ↔ ∃ i, C.read i x := by
  obtain ⟨g,e⟩ := C.graph s
  have r := C.agree s e
  have d : Defined B (one N R O) (fun i => ∃ x, C.read i x) := by
    refine exObj s ?_
    intro Y Δ π m x a
    exact C.test (m.num (show Term (one N R O).num id from .inl rfl)) a
  obtain ⟨t,p⟩ := SetTree.box g (d.close s)
  refine ⟨t,fun x => (p x).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨y,l⟩,rfl⟩
    exact ⟨i,(r _ _ l).symm ▸ l⟩
  rintro ⟨i,l⟩
  exact ⟨i,⟨x,l⟩,r _ _ l⟩

#print axioms collect
end Catalogue
end Inner

end OneY.WeakTR.Source
