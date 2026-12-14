import OneYTruth.Gap.SetTreeTerms

/-!
# A transitive set collapse of the class hull

The collapse is computed directly on the number indices for terms.
No collection of the uncollapsed Skolem values is required.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

namespace Skolem

variable {M : Obj A → Prop} {x y r : Obj A}

structure Names (M : Obj A → Prop) where
  read : N → Obj A → Prop
  test : Predicate read
  single : ∀ {i x y}, read i x → read i y → x = y
  range : ∀ x, M x ↔ ∃ i, read i x

namespace Names
variable (C : Names M)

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



def Maps (g : Diagram A) (x y : Obj A) := ∃ i, C.read i x ∧ node g i = y

theorem maps_def (g : Diagram A) : Relation (C.Maps g) := by
  intro X Γ x y h k
  refine exN ?_
  intro Y Δ π m i a
  exact (C.test a (h.comp m)).and ((node_def _ g _ a).expr.eq (k.comp m))

theorem equation {g : Diagram A} (e : ∀ i j, Link g i j ↔ C.edge i j)
    (p : C.Maps g x y) (z : Obj A) : mem z y ↔ ∃ w, mem w x ∧ C.Maps g w z := by
  obtain ⟨i,h,rfl⟩ := p
  rw [mem_node]
  constructor
  · rintro ⟨j,u,rfl⟩
    obtain ⟨w,v,l,m,n⟩ := (e _ _).mp u
    exact ⟨w,(C.single m h) ▸ n,j,l,rfl⟩
  rintro ⟨w,m,j,l,rfl⟩
  exact ⟨j,(e _ _).mpr ⟨_,_,l,h,m⟩,rfl⟩

end Names

structure Collapse (M : Obj A → Prop) (b : Obj A) where
  map : Obj A → Obj A → Prop
  test : Relation map
  domain : ∀ x, M x ↔ ∃ y, map x y
  range : ∀ y, mem y b ↔ ∃ x, map x y
  step : ∀ {x y}, map x y → ∀ z, mem z y ↔ ∃ w, mem w x ∧ map w z

theorem Names.collapse (C : Names M) : ∃ b, Nonempty (Collapse M b) := by
  obtain ⟨g,e⟩ := C.graph
  have d : Def A (SetTree.single D) (fun i => ∃ z, C.read i z) := by
    refine exObj ?_
    intro Y Δ π m z l
    exact C.test (m.num (arg D)) l.expr
  obtain ⟨b,q⟩ := box g d.close
  refine ⟨b,⟨C.Maps g,C.maps_def g,?_,?_,fun p => C.equation e p⟩⟩
  · intro x
    rw [C.range]
    exact ⟨fun ⟨i,l⟩ => ⟨_,i,l,rfl⟩,fun ⟨_,i,l,_⟩ => ⟨_,l⟩⟩
  intro y
  exact (q _).trans ⟨fun ⟨i,⟨x,l⟩,k⟩ => ⟨x,i,l,k⟩,fun ⟨x,i,l,k⟩ => ⟨i,⟨x,l⟩,k⟩⟩

namespace Collapse
variable (C : Collapse M b)

theorem left (p : C.map x y) : M x := (C.domain _).mpr ⟨y,p⟩
theorem right (p : C.map x y) : mem y b := (C.range _).mpr ⟨x,p⟩

include C in
theorem trans : Trans b := by
  intro x l y m
  obtain ⟨z,p⟩ := (C.range _).mp l
  obtain ⟨_,_,k⟩ := (C.step p _).mp m
  exact C.right k

theorem unique (p : C.map x y) (q : C.map x z) : y = z :=
  ext fun t => (C.step p t).trans (C.step q t).symm

theorem reflected (h : Extensional M) :
    ∀ z x y, C.map x z → C.map y z → x = y := by
  let P (z : Obj A) := ∀ x y, C.map x z → C.map y z → x = y
  have d : Property P := by
    intro X Γ z p
    refine allObj ?_
    intro Y Δ π m x a
    refine allObj ?_
    intro Z Θ ρ n y l
    let β := p.comp (m.trans n)
    let α := a.expr.comp n
    exact (C.test α β).imp ((C.test l.expr β).imp (α.eq l.expr))
  refine Property.induct (P := P) d ?_
  intro z prev x y p q
  refine h x y (C.left p) (C.left q) ?_
  intro v t
  obtain ⟨u,l⟩ := (C.domain _).mp t
  constructor
  · intro i
    have k := (C.step p _).mpr ⟨_,i,l⟩
    obtain ⟨w,m,g⟩ := (C.step q _).mp k
    exact prev _ k _ _ g l ▸ m
  intro i
  have k := (C.step q _).mpr ⟨_,i,l⟩
  obtain ⟨w,m,g⟩ := (C.step p _).mp k
  exact prev _ k _ _ g l ▸ m

theorem member (h : Extensional M) (p : C.map x y) (q : C.map i j) :
    mem x i ↔ mem y j := by
  refine ⟨fun m => (C.step q _).mpr ⟨_,m,p⟩,?_⟩
  intro m
  obtain ⟨_,n,l⟩ := (C.step q _).mp m
  exact C.reflected h _ _ _ l p ▸ n

theorem fixes (h : Trans a) (l : ∀ x, mem x a → M x) :
    ∀ x, mem x a → C.map x x := by
  let P (x : Obj A) := mem x a → C.map x x
  have d : Property P := fun p => (p.mem (Expr.const _ _)).imp (C.test p p)
  refine Property.induct (P := P) d ?_
  intro x prev m
  obtain ⟨y,k⟩ := (C.domain _).mp (l _ m)
  have e : x = y := by
    apply ext
    intro z
    rw [C.step k]
    constructor
    · intro n
      exact ⟨z,n,prev z n (h _ m _ n)⟩
    rintro ⟨v,n,u⟩
    exact C.unique (prev v n (h _ m _ n)) u ▸ n
  exact e.symm ▸ k

end Collapse

theorem names (b : Obj A) (tr : Trans b) (u : ∀ x, mem x b → L x) (m : mem (omega A) b)
    {R : Obj A → Obj A → Prop} (d : Relation R) :
    Seed (Coded b R) ∧ Nonempty (Names (Coded b R)) := by
  obtain ⟨c,p,h⟩ := closed b
  have e := bound d _ h p (h.trans _ p _ m) u
  refine ⟨⟨?_,?_,fun a k => a.pair k⟩,?_⟩
  · rintro x ⟨i,v⟩
    exact (e _ _ v).2
  · intro n
    exact literal (tr _ m _ ((numbers _ _).mpr ⟨_,rfl⟩))
  obtain ⟨⟨g,j⟩,rfl⟩ := points c
  let P (i : N) (x : Obj A) := Link g i j ∧ Value b R (node g i) x
  have k : Predicate P := by
    intro X Γ i x a l
    exact (Def.edge A (Term.const g.rel) a (Term.const _)).and
      (value_def b d (node_def _ g _ a).expr l)
  refine ⟨P,k,fun p q => unique _ d _ _ _ p.2 q.2,?_⟩
  intro x
  constructor
  · rintro ⟨i,v⟩
    obtain ⟨n,l,rfl⟩ := mem_elem.mp (e _ _ v).1
    exact ⟨n,l,v⟩
  rintro ⟨_,_,v⟩
  exact ⟨_,v⟩

theorem hull {P : (Obj A → Prop) → Prop} (d : Stable P) (h : Trans a)
    (l : ∀ x, mem x a → L x) (m : mem (omega A) a) :
    ∃ M b, Seed M ∧ P M ∧ ∃ C : Collapse M b, ∀ x, mem x a → C.map x x := by
  obtain ⟨R,q,k⟩ := d
  obtain ⟨u,⟨n⟩⟩ := names _ h l m q
  obtain ⟨b,⟨c⟩⟩ := n.collapse
  exact ⟨_,_,u,k _ u (replies _ q),c,c.fixes h (fun _ m => literal m)⟩

#print axioms hull
#print axioms Collapse.reflected
end Skolem

end Build

end OmegaY.PTO.Gap.SetTree
