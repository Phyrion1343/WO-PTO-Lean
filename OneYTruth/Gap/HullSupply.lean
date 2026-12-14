import OneYTruth.Gap.HullLists
import OneYTruth.Gap.BoundedSearch

/-!
# A single step closing every coded demand

Uniformly definable upward-closed demands are closed under universal
quantification over an internal natural number and over a finite index.
Use this once for each of the numerical parameters of the searches.
The closure step only needs the existence of a listing for its source,
not a uniform choice of bijections.
-/
namespace OmegaY.PTO.Gap.Thin.HullClosure
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function InternalHull Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {k r : ℕ} {A : Raw (Tests V)} {u v : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic u} {R : InternalHull.Rel k r (Axis H)}

open BoundedDef
variable {X : Type} {Γ : Set (X → U)}



structure Solved (H : HeadData V) (Γ : Set (X → U)) (P : X → Cut H → Prop) : Prop where
  test : Def V (up Γ label) (fun z => P z.1 z.2)
  mono : ∀ x, Monotone (P x)
  total : ∀ x, ∃ v, P x v

namespace Solved

theorem both {P Q : X → Cut H → Prop} (p : Solved H Γ P) (q : Solved H Γ Q) :
    Solved H Γ (fun x v => P x v ∧ Q x v) := by
  refine ⟨p.test.and q.test,fun x _ _ l t => ⟨p.mono x l t.1,q.mono x l t.2⟩,fun x => ?_⟩
  obtain ⟨u,h⟩ := p.total x
  obtain ⟨v,t⟩ := q.total x
  exact ⟨max u v,p.mono x (le_max_left _ _) h,q.mono x (le_max_right _ _) t⟩

theorem numerical (C : Resources H A) {P : X → Cut H → Num V → Prop}
    (p : Solved H (up Γ nat) (fun z y => P z.1 y z.2)) :
    Solved H Γ (fun x y => ∀ i, P x y i) := by
  have defn : Def V (up (up Γ label) nat)
      (fun z : (X × Cut H) × Num V => P z.1.1 z.1.2 z.2) := by
    apply p.test.comp (fun z : (X × Cut H) × Num V => ((z.1.1,z.2),z.1.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (Term.snd Γ label).fst nat
    rcases hj with rfl|⟨t,rfl⟩
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst label).fst nat
  refine ⟨defn.all (BoundedDef.numbers H),fun x _ _ l h i => p.mono (x,i) l (h i),fun x => ?_⟩
  refine C.bound (fun i v => P x v i) ?_ (fun i => p.total (x,i)) (fun i => p.mono (x,i))
  apply p.test.comp (fun z : Num V × Cut H => ((x,z.1),z.2))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact Term.snd _ _
  rcases hj with rfl|⟨t,rfl⟩
  · exact (show Term {nat} (nat (V := V)) from .inl rfl).fst label
  exact Term.const (t.val x)

theorem finite {I : Type} [Fintype I] {P : X → Cut H → I → Prop}
    (p : ∀ i, Solved H Γ (fun x y => P x y i)) :
    Solved H Γ (fun x y => ∀ i, P x y i) := by
  classical
  refine ⟨Def.finite H.height (fun i => (p i).test),
    fun x _ _ l h i => (p i).mono x l (h i),fun x => ?_⟩
  have aux (s : Finset I) : ∃ v, ∀ i ∈ s, P x v i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v,t,l⟩ := (chart H).lim _ (gamma_lt H)
      exact ⟨⟨v,l,t⟩,fun i m => (Finset.notMem_empty i m).elim⟩
    | @insert i s _ ih =>
      obtain ⟨u,t⟩ := ih
      obtain ⟨v,l⟩ := (p i).total x
      refine ⟨max u v,fun j b => ?_⟩
      rcases Finset.mem_insert.mp b with rfl|m
      · exact (p _).mono x (le_max_right _ _) l
      exact (p _).mono x (le_max_left _ _) (t j m)
  simpa only [Finset.mem_univ,forall_const] using aux Finset.univ

end Solved

variable {T : Fin r → U}
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (TupleCode.Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (rep : RowMatrix.Represents H A T R) (C : Resources H A)

def Ready (h : letI := numOrder H; KeyDecode.Numbers A)
    (R : InternalHull.Rel k r (Axis H)) {u : Cut H} (b : Listing u) (v : Cut H) :=
  (∀ n d m c, BoundPos A R b.iso n d m c v.val) ∧
    ∀ j q i, BoundNeg h R b.iso j q i v.val

set_option maxHeartbeats 400000 in
include P D rep C in
theorem ready {u : X → Cut H} {b : ∀ x, Listing (u x)}
    (t : Term Γ (fun x => (b x).graph.val)) :
    Solved H Γ (fun x => Ready h R (b x)) := by
  unfold Ready
  refine Solved.both ?_ ?_
  · refine Solved.numerical C (Solved.numerical C
      (Solved.numerical C (Solved.numerical C ?_)))
    refine ⟨?_,?_,?_⟩
    · let N := nat (V := V)
      let s := Term.snd Γ N
      let p := Term.snd (up Γ N) N
      let q := Term.snd (up (up Γ N) N) N
      let r := Term.snd (up (up (up Γ N) N) N) N
      exact Def.boundPos P D rep
        (fun z => (u z.1.1.1.1.1).property.2) (fun z => (b z.1.1.1.1.1).list)
        (((((t.fst N).fst N).fst N).fst N).fst label) ((((s.fst N).fst N).fst N).fst label)
        (((p.fst N).fst N).fst label) ((q.fst N).fst label) (r.fst label) (Term.snd _ _)
    · rintro x v y l f e
      obtain ⟨g,low,w⟩ := f e
      exact ⟨g,fun i => (low i).trans_le l,w⟩
    intro x
    obtain ⟨v,l,t,a⟩ := pos_total (R := R) (e := (b x.1.1.1.1).iso) h x.1.1.1.2 x.1.1.2 x.1.2 x.2
    exact ⟨⟨v,l,t⟩,a⟩
  refine Solved.finite (fun j => Solved.numerical C (Solved.numerical C ?_))
  refine ⟨?_,?_,?_⟩
  · let N := nat (V := V)
    exact Def.boundNeg (X := ((X × Num V) × Num V) × Cut H)
      (Γ := up (up (up Γ N) N) label)
      (u := fun z => (u z.1.1.1).val) (v := fun z => z.2.val)
      (g := fun z => (b z.1.1.1).graph) (e := fun z => (b z.1.1.1).iso)
      (q := fun z => z.1.1.2) (i := fun z => z.1.2) P D h rep
      (fun z => (u z.1.1.1).property.2) (fun z => (b z.1.1.1).list) j
      (((t.fst N).fst N).fst label) (((Term.snd Γ N).fst N).fst label)
      ((Term.snd (up Γ N) N).fst label) (Term.snd _ _)
  · rintro x v y l f e
    obtain ⟨m,D,g,low,w⟩ := f e
    exact ⟨m,D,g,fun i => (low i).trans_le l,w⟩
  intro x
  obtain ⟨v,l,t,a⟩ := neg_total (R := R) (e := (b x.1.1).iso) h j x.1.2 x.2
  exact ⟨⟨v,l,t⟩,a⟩

def Closes (h : letI := numOrder H; KeyDecode.Numbers A)
    (R : InternalHull.Rel k r (Axis H)) (u v : Cut H) :=
  ∃ b : Listing u, Ready h R b v

include P D rep C in
theorem closes_def :
    Def V (up {label} label) (fun z => Closes h R z.1 z.2) := by
  let Δ := up {label (H := H)} (label (H := H))
  have l : Term Δ (fun p => label p.1) :=
    (show Term {label} (label (H := H)) from .inl rfl).fst label
  refine some_list (u := Prod.fst) l (S := fun p b => Ready h R b p.2) ?_
  intro Y Γ π m b t
  have a := (ready P D h rep C (u := fun x => (π x).1) (b := b) t).test
  apply a.comp (fun y : Y => (y,(π y).2))
  rintro _ (rfl|⟨i,rfl⟩)
  · exact m.term (Term.snd _ _)
  exact .inl i.property

include P D rep C in
theorem closes_total (hc : Graph.HC (part V)) (u : Cut H) :
    ∃ v, Closes h R u v := by
  obtain ⟨b⟩ := has_listing H hc u
  have s := ready P D h rep C (u := fun _ : Unit => u)
    (Γ := ∅) (b := fun _ => b) (Term.const b.graph.val)
  obtain ⟨v,p⟩ := s.total ()
  exact ⟨v,b,p⟩

include P D h rep C in
theorem chain (F : Frame V (fun _ => True)) (hc : Graph.HC (part V))
    (z : Axis H) (lt : z < a H) :
    letI := numOrder H
    Nonempty (Chain H (DiagramCode.Coded A) R z) := by
  letI := numOrder H
  refine build F h C.lists (Closes h R) (closes_def P D h rep C)
    (closes_total P D h rep C hc) ?_ z lt
  rintro u v ⟨b,pos,neg⟩
  exact ofBounds D F h u.property.2 b.list pos neg

include rep in
theorem chains (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V)) (no : ¬ ∃ f, Graph.Surj V f H.omega H.height)
    (L : Listings H) :
    letI := numOrder H
    ∀ z, z < a H → Nonempty (Chain H (DiagramCode.Coded A) R z) := by
  letI := numOrder H
  obtain ⟨proj⟩ := EdgeCode.projections F A h.zero h.succ law mix
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  exact chain (PairGraph.binary H F A law plus times) D h rep ⟨L,proj,no⟩ F hc

#print axioms ready
#print axioms chains

end OmegaY.PTO.Gap.Thin.HullClosure
