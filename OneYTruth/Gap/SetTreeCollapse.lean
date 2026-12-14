import OneYTruth.Gap.SetTreeGraph
import OneYTruth.Gap.SetRank

/-!
# Well-founded collapse without a scheme of unrestricted replacement

All presentations of a point receive the same predecessor set. One
binary relation on the original number domain therefore suffices to
code the entire collapse at once, including for domains with redundant
presentations. The assumption is minimality for internal subsets only.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {x r₀ : Obj A} {g : Diagram A}

def Relates (g : Diagram A) (x r : Obj A) (i j : N) :=
  mem (node g i) x ∧ mem (node g j) x ∧ Graph.Entry (V A) r (node g i) (node g j)

theorem relates (g : Diagram A) (x r : Obj A) : Family A (Relates g x r) := by
  intro X Γ u v l k
  let a := (node_def Γ g u l).expr
  let b := (node_def Γ g v k).expr
  let c := Expr.const Γ x
  exact (a.mem c).and ((b.mem c).and ((Expr.const Γ r).entry a b))

theorem induction_on_indices (g : Diagram A) (m : SetRank.Min (V A) x r₀) :
    Induct D (Relates g x r₀) := by
  intro P p s i
  by_contra h
  have bad (i) (e : ¬ P i) : mem (node g i) x := by
    by_contra n
    exact e (s i fun _ l => (n l.2.1).elim)
  have t : Property (fun y => ∃ j, ¬P j ∧ node g j = y) := by
    intro X Γ f a
    refine exN ?_
    intro Y Δ π w j k
    exact (Def.mem A k (Term.const (⟨P,p⟩ : R D))).neg.and
      ((node_def _ g _ k).expr.eq (a.comp w))
  obtain ⟨b,e⟩ := t.separate x
  obtain ⟨y,l,k⟩ := m b (fun _ d => ((e _).mp d).1)
    ⟨_,(e _).mpr ⟨bad _ h,i,h,rfl⟩⟩
  obtain ⟨_,j,f,rfl⟩ := (e _).mp l
  exact f (s _ fun u a => Classical.byContradiction fun n =>
    k _ ((e _).mpr ⟨a.1,u,n,rfl⟩) a.2.2)

theorem rank_diagram (g : Diagram A) (m : SetRank.Min (V A) x r₀) :
    ∃ h : Diagram A, ∀ i j, Link h i j ↔ Relates g x r₀ i j := by
  obtain ⟨c,e⟩ := encode (P := Relates g x r₀) (A := A) (fun _ _ => relates g x r₀)
  have q : Edge A c = Relates g x r₀ := funext fun i => funext fun j => propext (e i j)
  exact ⟨⟨c,q.symm ▸ induction_on_indices g m⟩,e⟩

theorem collapse_graph (m : SetRank.Min (V A) x r₀) :
    ∃ f b, Graph.OnDomain (V A) f x ∧ Graph.Onto (V A) f b ∧
      ∀ i y, Graph.Entry (V A) f i y → ∀ u, mem u y ↔
        ∃ j, mem j x ∧ Graph.Entry (V A) r₀ j i ∧ Graph.Entry (V A) f j u := by
  obtain ⟨⟨g,l⟩,rfl⟩ := points x
  let x := node g l
  obtain ⟨h,e⟩ := rank_diagram g m
  obtain ⟨t,k⟩ := cover h
  let P (i y : Obj A) := mem i x ∧ ∃ j, node g j = i ∧ node h j = y
  have d : Relation P := by
    intro X Γ i y a b
    refine (a.mem (Expr.const _ _)).and (exN ?_)
    intro Y Δ π w j c
    exact ((node_def _ g _ c).expr.eq (a.comp w)).and ((node_def _ h _ c).expr.eq (b.comp w))
  have b (i y) (w : P i y) : mem i x ∧ mem y t :=
    ⟨w.1,(k _).mpr (by obtain ⟨j,_,q⟩ := w.2; exact ⟨j,q⟩)⟩
  have u (i) (z : mem i x) : ∃ y, P i y := by
    obtain ⟨j,_,rfl⟩ := mem_node.mp z
    exact ⟨_,z,j,rfl,rfl⟩
  have s (i y z) (a : P i y) (b : P i z) : y = z := by
    obtain ⟨j,rfl,rfl⟩ := a.2
    obtain ⟨v,w,rfl⟩ := b.2
    apply ext
    intro q
    rw [mem_node,mem_node]
    refine exists_congr fun n => and_congr ?_ Iff.rfl
    rw [e,e]
    unfold Relates
    rw [w]
  obtain ⟨f,onF,spec⟩ := function d b u s
  have range : Property (fun y => ∃ i, Graph.Entry (V A) f i y) := by
    intro X Γ y l
    refine exObj ?_
    intro Y Δ π w i c
    exact (Expr.const _ _).entry c.expr (l.comp w)
  obtain ⟨z,o⟩ := range.separate t
  refine ⟨f,z,onF,fun y => (o y).trans (and_iff_right_of_imp
    (fun ⟨i,a⟩ => (b i y ((spec _ _).mp a)).2)),?_⟩
  intro i y v q
  obtain ⟨a,n,rfl,rfl⟩ := (spec i y).mp v
  rw [mem_node]
  constructor
  · rintro ⟨j,l,rfl⟩
    obtain ⟨c,_,r⟩ := (e _ _).mp l
    exact ⟨_,c,r,(spec _ _).mpr ⟨c,j,rfl,rfl⟩⟩
  rintro ⟨j,c,r,d⟩
  obtain ⟨_,u,rfl,rfl⟩ := (spec _ _).mp d
  exact ⟨_,(e _ _).mpr ⟨c,a,r⟩,rfl⟩

theorem collapse (m : SetRank.Min (V A) x r₀) :
    ∃ f b, (∀ i, mem i x → ∃ y, mem y b ∧ Graph.Entry (V A) f i y) ∧
      ∀ i y, Graph.Entry (V A) f i y → ∀ u, mem u y ↔
        ∃ j, mem j x ∧ Graph.Entry (V A) r₀ j i ∧ Graph.Entry (V A) f j u := by
  obtain ⟨f,b,onF,onto,e⟩ := collapse_graph m
  refine ⟨f,b,fun i a => ?_,e⟩
  obtain ⟨y,t,_⟩ := onF.2 i a
  exact ⟨y,(onto y).mpr ⟨i,t⟩,t⟩

#print axioms collapse_graph
#print axioms collapse

end OmegaY.PTO.Gap.SetTree
