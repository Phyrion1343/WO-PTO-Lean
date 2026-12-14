import OneYTruth.Gap.SetTreeLTerms

/-!
# Internal collapse of an internally countable class

The class itself may be unbounded in the background. Pull membership
back to a subset of the integers and collapse that set relation.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {S : Obj A → Prop} {l : Listing S} {x y z i j r c t : Obj A}

theorem Listing.outer (l : Listing S) : Relation l.read := by
  intro X Γ i x h k
  exact (Binary.pull (R := l.read) l.test h k).congr fun _ => ⟨fun p => p.2.2,
    fun p => ⟨(omega_L _).down (l.typed p).1,(l.typed p).2,p⟩⟩

def Listing.edge (l : Listing S) (i j : Obj A) :=
  ∃ x y, l.read i x ∧ l.read j y ∧ mem x y

theorem Listing.edge_def (l : Listing S) : Binary l.edge := by
  intro X Γ i j a b
  have d : Def Γ (fun t => ∃ x, L x ∧ ∃ y, L y ∧
      l.read (i t) x ∧ l.read (j t) y ∧ mem x y) := by
    refine exL ?_
    intro Y Δ π m x h
    refine exL ?_
    intro Z Θ ρ n y k
    exact (l.test (a.comp (m.trans n)) (h.comp n)).and
      ((l.test (b.comp (m.trans n)) k).and (Def.mem (h.comp n) k))
  refine d.congr fun _ => ⟨fun ⟨x,_,y,_,q⟩ => ⟨x,y,q⟩,?_⟩
  rintro ⟨x,y,h,k,p⟩
  exact ⟨_,(l.typed h).2,_,(l.typed k).2,h,k,p⟩

theorem Listing.domain (l : Listing S) :
    ∃ a, L a ∧ ∀ i, mem i a ↔ ∃ x, l.read i x := by
  have d : Unary (fun i => ∃ x, L x ∧ l.read i x) := by
    intro X Γ i p
    refine exL ?_
    intro Y Δ π m x h
    exact l.test (p.comp m) h
  obtain ⟨a,k,r⟩ := d.separate (omega_L A)
  exact ⟨a,k,fun i => (r _).trans ⟨fun ⟨_,x,_,h⟩ => ⟨x,h⟩,
    fun ⟨_,h⟩ => ⟨(l.typed h).1,_,(l.typed h).2,h⟩⟩⟩

theorem Listing.minimal (h : ∀ i, mem i a ↔ ∃ x, l.read i x)
    (p : ∀ i j, Graph.Entry (V A) r i j ↔ l.edge i j) :
    Collapse.Minimal a r := by
  intro b _ sub m
  by_contra f
  let P (x : Obj A) := ∀ i, mem i b → ¬l.read i x
  have d : Property P := by
    intro X Γ x e
    refine allObj ?_
    intro Y Δ π w i t
    exact (t.expr.mem (Expr.const _ _)).imp (l.outer t.expr (e.comp w)).neg
  obtain ⟨i,k⟩ := m
  obtain ⟨x,g⟩ := (h _).mp (sub _ k)
  refine Property.induct (P := P) d ?_ x i k g
  intro x prev i k t
  refine f ⟨_,k,?_⟩
  intro j q e
  obtain ⟨u,v,s,a,n⟩ := (p _ _).mp e
  obtain rfl := l.single a t
  exact prev _ n _ q s

theorem Listing.collapse (l : Listing S) :
    ∃ t, HC t ∧ Nonempty (Skolem.Collapse S t) := by
  obtain ⟨a,k,h⟩ := l.domain
  have b (i j) (p : l.edge i j) : mem i a ∧ mem j a := by
    obtain ⟨x,y,e,u,_⟩ := p
    exact ⟨(h _).mpr ⟨_,e⟩,(h _).mpr ⟨_,u⟩⟩
  obtain ⟨r,d,_,p⟩ := Relative.relation l.edge_def k k b
  obtain ⟨f,t,w,v,onF,q,eq⟩ := Collapse.collapse k d (Listing.minimal h p)
  let M (x y) := ∃ i, l.read i x ∧ Graph.Entry (V A) f i y
  have test : Relation M := by
    intro X Γ x y u g
    refine exObj ?_
    intro Y Δ π m i a
    exact (l.outer a.expr (u.comp m)).and
      ((Expr.const _ _).entry a.expr (g.comp m))
  have domain (x) : S x ↔ ∃ y, M x y := by
    refine ⟨?_,fun ⟨_,_,c,_⟩ => l.exact c⟩
    intro s
    obtain ⟨i,a⟩ := (l.covers _).mp s
    obtain ⟨y,u,_⟩ := onF.2 _ ((h _).mpr ⟨_,a⟩)
    exact ⟨y,i,a,u⟩
  have range (y) : mem y t ↔ ∃ x, M x y := by
    refine (q _).trans ⟨?_,fun ⟨_,i,_,w⟩ => ⟨i,w⟩⟩
    rintro ⟨i,w⟩
    obtain ⟨x,g⟩ := (h _).mp (onF.domain w)
    exact ⟨x,i,g,w⟩
  have step {x y} (m : M x y) (z) : mem z y ↔ ∃ u, mem u x ∧ M u z := by
    obtain ⟨i,u,g⟩ := m
    rw [eq _ _ g]
    constructor
    · rintro ⟨j,_,n,e⟩
      obtain ⟨y,w,s,b,t⟩ := (p _ _).mp n
      obtain rfl := l.single b u
      exact ⟨_,t,j,s,e⟩
    rintro ⟨w,s,j,n,e⟩
    exact ⟨j,onF.domain e,(p _ _).mpr ⟨_,_,n,u,s⟩,e⟩
  let C : Skolem.Collapse S t := ⟨M,test,domain,range,step⟩
  have smallA : Small (fun i => mem i a) := (Small.nats A).sub
    (fun u => Def.mem u (Term.const k)) (by
      intro i m
      obtain ⟨_,s⟩ := (h _).mp m
      exact (l.typed s).1)
  have smallT : Small (fun y => mem y t) := by
    refine (smallA.map (R := Graph.Entry (V A) f) (fun i y => Def.entry (.const w) i y)
      (fun _ _ _ _ u p => onF.single u p) (fun _ _ _ p => (coords w p).2)).congr ?_
    intro y
    exact (exists_congr fun _ => and_iff_right_of_imp fun e => onF.domain e).trans (q _).symm
  exact ⟨t,from_subset smallT (fun _ _ h => C.trans _ h _) v (fun _ p => p),⟨C⟩⟩

#print axioms Listing.collapse

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
