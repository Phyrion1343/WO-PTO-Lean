import OneYTruth.Gap.HullListings
import OneYTruth.Gap.OracleRows

/-! # Countable closure for bounded lookups
Adapt the represented-table argument of BoundedSearch and HullSupply.
The old part can now be queried locally and need not be collected
into a table by outer replacement. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Search
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}
variable {k : ℕ} {R : InternalHull.Rel k r (Axis H)}

def Query (H : HeadData V) (R : InternalHull.Rel k r (Axis H)) :=
  ∀ {X : Type} {Γ : Set (X → U)}, Oracle H Γ (fun _ => R)

open HullClosure Enumeration
open Def
section
variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (rep : Query H R)
    {u v : X → Axis H} {g : X → Old V} {e : ∀ x, Num V ≃ Set.Iic (u x)}
    {n d m c q i : X → Num V}

include P D rep

theorem hasPos (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (tn : Term Γ (fun x => (n x).val))
    (td : Term Γ (fun x => (d x).val)) (tm : Term Γ (fun x => (m x).val))
    (tc : Term Γ (fun x => (c x).val)) (tv : Term Γ (fun x => (v x).val)) :
    letI := numOrder H
    Def V Γ (fun x => ∃ f, Low f (v x) ∧ Pos A R (e x) (n x) (d x) (m x) (c x) f) := by
  letI := numOrder H
  have test : Def V Γ (fun x => ∃ f, Coded H (n x) f ∧ Low f (v x) ∧
      Pos A R (e x) (n x) (d x) (m x) (c x) f) := by
    refine some_tuple (num_lt H) tn ?_
    intro Y Θ π z g' f t
    refine (low (num_lt H) t (Eval.axis (z.term tv))).and
      ((Oracle.holds (num_lt H) P D (rep (Γ := Θ)) t (z.term td) (Eval.constAxis (a H))).and ?_)
    refine ix (num_lt H) t.width H ?_
    intro Z Λ ρ l i j
    let b := z.trans l
    have digit := Eval.op D (Eval.number H (b.term tc)) (Eval.number H j)
    exact (Eval.num_lt (Eval.number H j) (Eval.number H (b.term tm))).imp
      (Eval.axis_eq ((t.comp l).atIndex (u := i) j)
        (Eval.read (fun _ => hi _) (fun _ => list _) (b.term tg) digit))
  exact test.congr fun x => exists_congr fun f =>
    ⟨fun h => h.2,fun h => ⟨h.2.1.code,h⟩⟩

theorem boundPos (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (tn : Term Γ (fun x => (n x).val))
    (td : Term Γ (fun x => (d x).val)) (tm : Term Γ (fun x => (m x).val))
    (tc : Term Γ (fun x => (c x).val)) (tv : Term Γ (fun x => (v x).val)) :
    Def V Γ (fun x => BoundPos A R (e x) (n x) (d x) (m x) (c x) (v x)) := by
  letI := numOrder H
  have p := hasPos P D rep hi list tg tn td tm tc (v := fun _ => a H) (Term.const _)
  have test : Def V Γ (fun x => ∃ f, Pos A R (e x) (n x) (d x) (m x) (c x) f) :=
    p.congr fun _ => exists_congr fun _ => ⟨And.right,fun f => ⟨f.1.low,f⟩⟩
  exact test.imp (hasPos P D rep hi list tg tn td tm tc tv)

include h in
theorem boundNeg (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (j : Fin r) (tg : Term Γ (fun x => (g x).val)) (tq : Term Γ (fun x => (q x).val))
    (ti : Term Γ (fun x => (i x).val)) (tv : Term Γ (fun x => (v x).val)) :
    Def V Γ (fun x => BoundNeg h R (e x) j (q x) (i x) (v x)) := by
  letI := numOrder H
  have w := KeyVar.of_code (k := k) D h hi list tg tq
  have b := Eval.read hi list tg (Eval.number H ti)
  have t := Eval.constAxis (Γ := Γ) (a H)
  have p := Oracle.hasFailure (R := fun _ : X => R) (num_lt H) P D (@rep X Γ) t j w b t
  have test : Def V Γ (fun x => ∃ m D f, Neg h R (e x) j (q x) (i x) m D f) :=
    p.congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      ⟨And.right,fun f => ⟨f.2.1.low,f⟩⟩
  exact test.imp (Oracle.hasFailure (R := fun _ : X => R) (num_lt H) P D (@rep X Γ) t j w b (Eval.axis tv))


end
section
variable
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (TupleCode.Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (rep : Query H R) (C : Resources H A)

set_option maxHeartbeats 400000 in
include P D rep C in
theorem ready {u : X → Cut H} {b : ∀ x, Listing (u x)}
    (t : Term Γ (fun x => (b x).graph.val)) :
    Solved H Γ (fun x => HullClosure.Ready h R (b x)) := by
  unfold HullClosure.Ready
  refine Solved.both ?_ ?_
  · refine Solved.numerical C (Solved.numerical C
      (Solved.numerical C (Solved.numerical C ?_)))
    refine ⟨?_,?_,?_⟩
    · let N := nat (V := V)
      let s := Term.snd Γ N
      let p := Term.snd (up Γ N) N
      let q := Term.snd (up (up Γ N) N) N
      let r := Term.snd (up (up (up Γ N) N) N) N
      exact boundPos P D rep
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
    exact boundNeg (X := ((X × Num V) × Num V) × Cut H)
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

include P D rep C in
theorem closes_def :
    Def V (up {label} label) (fun z => Closes h R z.1 z.2) := by
  let Δ := up {label (H := H)} (label (H := H))
  have l : Term Δ (fun p => label p.1) :=
    (show Term {label} (label (H := H)) from .inl rfl).fst label
  refine some_list (u := Prod.fst) l (S := fun p b => HullClosure.Ready h R b p.2) ?_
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
  refine HullClosure.build F h C.lists (Closes h R) (closes_def P D h rep C)
    (closes_total P D h rep C hc) ?_ z lt
  rintro u v ⟨b,pos,neg⟩
  exact ofBounds D F h u.property.2 b.list pos neg


end

#print axioms chain
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Search
