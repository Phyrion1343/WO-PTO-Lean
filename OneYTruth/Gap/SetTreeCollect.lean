import OneYTruth.Gap.SetTreeDefLevel

/-!
# Collecting a transitive class with a common domain of names

A definable partial function of a natural number is enough to
describe a set if every element of every value also has a name.
Class induction makes its pulled-back membership relation internally
well-founded. No choice of a sequence of presentations is needed.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {a b d f n t s v : Obj A} {p q l o : X → Obj A}

def Predicate (P : N → Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx D X} {i : X → N} {x : X → Obj A},
    Term Γ.num i → Expr Γ x → Def A Γ (fun y => P (i y) (x y))

structure Names (A : Arithmetic W D) where
  read : N → Obj A → Prop
  test : Predicate read
  single : ∀ {i x y}, read i x → read i y → x = y
  down : ∀ {i x y}, read i x → mem y x → ∃ j, read j y

namespace Names
variable (C : Names A)
def edge (i j : N) := ∃ x y, C.read i x ∧ C.read j y ∧ mem x y

theorem edge_def : Family A C.edge := by
  intro X Γ i j a b
  refine exObj ?_
  intro Y Δ π m x k
  refine exObj ?_
  intro Z Θ ρ n y l
  exact (C.test ((m.trans n).num a) (k.expr.comp n)).and
    ((C.test ((m.trans n).num b) l.expr).and ((k.expr.comp n).mem l.expr))

theorem ind : Induct D C.edge := by
  intro P p h
  let Q (x : Obj A) := ∀ i, C.read i x → P i
  have d : Property Q := by
    intro X Γ x l
    refine allN ?_
    intro Y Δ π m i a
    exact (C.test a (l.comp m)).imp (Def.mem A a (Term.const (⟨P,p⟩ : R D)))
  have r : ∀ x, Q x := by
    refine Property.induct (P := Q) d ?_
    intro x s i t
    apply h
    rintro j ⟨y,z,l,k,e⟩
    obtain rfl := C.single k t
    exact s _ e _ l
  intro i
  apply h
  rintro j ⟨x,y,a,_,_⟩
  exact r _ _ a

theorem graph : ∃ g : Diagram A, ∀ i j, Link g i j ↔ C.edge i j := by
  obtain ⟨r,k⟩ := encode (P := C.edge) (A := A) (fun _ _ => C.edge_def)
  have e : Edge A r = C.edge := funext fun i => funext fun j => propext (k i j)
  exact ⟨⟨r,e.symm ▸ C.ind⟩,k⟩

theorem agree {g : Diagram A} (e : ∀ i j, Link g i j ↔ C.edge i j) :
    ∀ i x, C.read i x → node g i = x := by
  let P (i : N) := ∀ x, C.read i x → node g i = x
  have d : Def A (SetTree.single D) P := by
    refine allObj ?_
    intro Y Δ π m x a
    exact (C.test (m.num (arg D)) a.expr).imp
      ((node_def _ g _ (m.num (arg D))).expr.eq a.expr)
  refine g.ind _ d.close ?_
  intro i t x l
  apply ext
  intro y
  rw [mem_node]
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
  obtain ⟨g,e⟩ := C.graph
  have r := C.agree e
  have d : Def A (SetTree.single D) (fun i => ∃ x, C.read i x) := by
    refine exObj ?_
    intro Y Δ π m x a
    exact C.test (m.num (arg D)) a.expr
  obtain ⟨t,p⟩ := box g d.close
  refine ⟨t,fun x => (p x).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨y,l⟩,rfl⟩
    exact ⟨i,(r _ _ l).symm ▸ l⟩
  rintro ⟨i,l⟩
  exact ⟨i,⟨x,l⟩,r _ _ l⟩

end Names

structure Indexing (a : Obj A) where
  read : Obj A → Obj A → Prop
  test : Relation read
  single : ∀ {i x y}, mem i a → read i x → read i y → x = y
  down : ∀ {i x y}, mem i a → read i x → mem y x → ∃ j, mem j a ∧ read j y

theorem Indexing.collect (C : Indexing a) :
    ∃ t, ∀ x, mem x t ↔ ∃ i, mem i a ∧ C.read i x := by
  obtain ⟨⟨g,k⟩,rfl⟩ := points a
  let P (i : N) (x : Obj A) := Link g i k ∧ C.read (node g i) x
  have d : Predicate P := by
    intro X Γ i x l q
    exact (Def.edge A (Term.const g.rel) l (Term.const _)).and (C.test (node_def _ g _ l).expr q)
  have s {i x y} (l : P i x) (q : P i y) : x = y :=
    C.single (mem_node.mpr ⟨_,l.1,rfl⟩) l.2 q.2
  have u {i x y} (l : P i x) (q : mem y x) : ∃ j, P j y := by
    obtain ⟨j,m,r⟩ := C.down (mem_node.mpr ⟨_,l.1,rfl⟩) l.2 q
    obtain ⟨n,t,rfl⟩ := mem_elem.mp m
    exact ⟨n,t,r⟩
  let n : Names A := ⟨P,d,s,u⟩
  obtain ⟨t,h⟩ := n.collect
  refine ⟨t,fun x => (h x).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,l,v⟩
    exact ⟨_,mem_node.mpr ⟨i,l,rfl⟩,v⟩
  rintro ⟨y,l,r⟩
  obtain ⟨i,w,rfl⟩ := mem_elem.mp l
  exact ⟨i,w,r⟩

#print axioms Names.collect
#print axioms Indexing.collect

end OmegaY.PTO.Gap.SetTree
