import OneYTruth.BareGap.LocalRequest

/-! The one-step calculation uses no extraneous ambient parameters. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open EdgeCode
open BoundedDef (up place place_val)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

open RowMatrix
open RowRec (Index key price restore place_restore valid encode State Pack fields Code lookup clause)
section
variable {P : X × U → Prop} {f g u : X → U}

theorem exists_mem (t : Term H Γ f) (p : Def H (up Γ id) P) :
    Def H Γ (fun x => ∃ y, Mem V y (f x) ∧ P (x,y)) := by
  exact p.exIn t (fun _ _ => ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩)

theorem forall_mem (t : Term H Γ f) (p : Def H (up Γ id) P) :
    Def H Γ (fun x => ∀ y, Mem V y (f x) → P (x,y)) :=
  (exists_mem t p.neg).neg.congr fun _ => by simp

theorem pair (a : Term H Γ f) (b : Term H Γ g) (c : Term H Γ u) :
    Def H Γ (fun x => Graph.Pair V (f x) (g x) (u x)) := by
  refine ⟨Val.Bounded.ordered 8 9 10,Val.Bounded.ordered_small (.inr (by decide)),
    fun i => if i = 8 then f else if i = 9 then g else u,?_,fun x => ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  simp [EdgeCode.Sat,Val.Bounded.ordered_real (by unfold Delta.Clean; omega : Delta.Clean 8)
    (by unfold Delta.Clean; omega : Delta.Clean 9)
    (by unfold Delta.Clean; omega : Delta.Clean 10)]

end

structure Var (H : HeadData V) (Γ : Set (X → U)) (s : X → Index H k r) : Prop where
  target : Point H Γ (fun x => (s x).target)
  band : ∀ j, Def H Γ (fun x => (s x).band = j)
  digits : ∀ i, Point H Γ (fun x => (s x).digits i)

namespace Var
variable {s t : X → Index H k r}
theorem comp (c : Var H Γ s) {π : Y → X} (m : Map H Δ Γ π) : Var H Δ (s ∘ π) :=
  ⟨m.point c.target,fun j => (c.band j).comp π m,fun i => m.point (c.digits i)⟩

theorem keyVar (c : Var H Γ s) : KeyVar H Γ (fun x => key (s x)) :=
  ⟨fun _ => valid _,fun i => by
    change Point H Γ (fun x => place H (restore ((s x).digits i)))
    simpa only [place_restore] using (c.digits i)⟩

theorem of_key (j : Fin r) {q : X → Key k (Axis H)} {b : X → Axis H}
    (c : KeyVar H Γ q) (e : Point H Γ b) :
    Var H Γ (fun x => encode (b x) j (q x)) :=
  ⟨e,fun i => Def.constProp H (j = i),c.part⟩

theorem const (s : Index H k r) : Var H Γ (fun _ => s) :=
  ⟨Eval.constAxis _,fun i => Def.constProp H (s.band = i),fun _ => Eval.constAxis _⟩

theorem split (c : Var H Γ s) {P : X → Fin r → Prop} (h : ∀ j, Def H Γ (fun x => P x j)) :
    Def H Γ (fun x => P x (s x).band) :=
  (Def.any H (fun j => (c.band j).and (h j))).congr fun _ => by simp

theorem lt (c : Var H Γ s) (d : Var H Γ t) : Def H Γ (fun x => s x < t x) := by
  have q : Def H Γ (fun x => price (s x) < price (t x)) := by
    exact c.split (P := fun x i => InternalHull.Price i (key (s x)) < price (t x)) fun i =>
      d.split (P := fun x j => InternalHull.Price i (key (s x)) < InternalHull.Price j (key (t x)))
        (fun j => c.keyVar.earlier d.keyVar i j)
  exact ((Eval.axis_lt c.target d.target).or
    ((Eval.axis_eq c.target d.target).and q)).congr fun _ => RowRec.earlier.symm

theorem le (c : Var H Γ s) (d : Var H Γ t) : Def H Γ (fun x => s x ≤ t x) :=
  (d.lt c).neg.congr fun _ => not_lt

theorem eq (c : Var H Γ s) (d : Var H Γ t) : Def H Γ (fun x => s x = t x) :=
  ((c.le d).and (d.le c)).congr fun _ => le_antisymm_iff.symm
end Var

theorem allAxis {P : X → Axis H → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ b : Y → Axis H, Point H Δ b → Def H Δ (fun y => P (π y) (b y))) :
    Def H Γ (fun x => ∀ y, P x y) := by
  obtain ⟨_,u⟩ := digit_bound H
  exact (p Prod.fst (Map.fst H Γ Axis.val) Prod.snd (Eval.axis (Term.snd H _ _))).all (axes H u)

theorem exAxis {P : X → Axis H → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ b : Y → Axis H, Point H Δ b → Def H Δ (fun y => P (π y) (b y))) :
    Def H Γ (fun x => ∃ y, P x y) :=
  (allAxis (P := fun x y => ¬P x y) fun π m b c => (p π m b c).neg).neg.congr fun _ => by simp

theorem allIndex {P : X → Index H k r → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ s : Y → Index H k r, Var H Δ s → Def H Δ (fun y => P (π y) (s y))) :
    Def H Γ (fun x => ∀ s, P x s) := by
  have q : Def H Γ (fun x => ∀ b j d, P x ⟨b,j,d⟩) := by
    refine allAxis ?_
    intro Y Δ π m b c
    refine Def.finite H ?_
    intro j
    obtain ⟨_,u⟩ := digit_bound H
    refine Def.vectors (axes H u) (fun _ (a : Axis H) => a) ?_ ?_
    · exact (Def.constProp H True).congr fun _ => by simp
    intro Z Θ ρ n d l
    exact p _ (m.trans n) (fun z => ⟨b (ρ z),j,d z⟩)
      ⟨n.point c,fun i => Def.constProp H (j = i),fun i => Eval.axis (l i)⟩
  exact q.congr fun _ => ⟨fun h s => h s.target s.band s.digits,fun h _ _ _ => h _⟩

theorem exIndex {P : X → Index H k r → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ s : Y → Index H k r, Var H Δ s → Def H Δ (fun y => P (π y) (s y))) :
    Def H Γ (fun x => ∃ s, P x s) :=
  (allIndex (P := fun x y => ¬P x y) fun π m b c => (p π m b c).neg).neg.congr fun _ => by simp

variable {z i b j x : X → U}

theorem quad_small (a : Term H Γ z) (t : Term H Γ i) (v : Term H Γ b) (p : Term H Γ j)
    (w : Term H Γ x) : Def H Γ (fun y => Quad V (z y) (i y) (b y) (j y) (x y)) := by
  let e := Term.snd H Γ (id : U → U)
  let l := Term.snd H (up Γ id) (id : U → U)
  let r := Term.snd H (up (up Γ id) id) (id : U → U)
  exact exists_mem a (exists_mem e (exists_mem (e.fst id)
    ((pair (((a.fst id).fst id).fst id) (l.fst id) r).and
    ((pair (l.fst id) (((t.fst id).fst id).fst id) (((v.fst id).fst id).fst id)).and
     (pair r (((p.fst id).fst id).fst id) (((w.fst id).fst id).fst id))))))

theorem record_small (d : ℕ) (A : Raw (Tests V)) {s : X → Addr H r} {y : X → Axis H}
    (a : Term H Γ z) (t : Var H Γ s) (v : Point H Γ y) :
    Def H Γ (fun w => Record d A (z w) (s w) (y w)) := by
  refine t.split (P := fun w i => Quad V (z w) (num A i.val) (s w).target.val
    (if i.val < d then (s w).digits 0 else (s w).target).val (y w).val) ?_
  intro i
  have q : Point H Γ (fun w => if i.val < d then (s w).digits 0 else (s w).target) := by
    by_cases h : i.val < d
    · simp only [if_pos h]; exact t.digits _
    simp only [if_neg h]; exact t.target
  exact Eval.useAxis v (Eval.useAxis (t.target.fst Axis.val)
    (Eval.useAxis ((q.fst Axis.val).fst Axis.val)
      (quad_small (((a.fst Axis.val).fst Axis.val).fst Axis.val)
        (Term.const H (.old (H.num_old (Sentence.num A i.val))))
        ((Term.snd H (up Γ Axis.val) Axis.val).fst Axis.val)
        (Term.snd H _ Axis.val)
        (((Term.snd H Γ Axis.val).fst Axis.val).fst Axis.val))))

def Knows (H : HeadData V) (Γ : Set (X → U)) (W : X → State H k r) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
    ∀ {s : Y → Index H k r} {x : Y → Axis H}, Var H Δ s → Point H Δ x →
    Def H Δ (fun y => W (π y) (s y) (x y))

theorem fetch_small (d : ℕ) (A : Raw (Tests V)) {g : X → U} (tg : Term H Γ g) :
    Knows H Γ (fun w => fetch (r := r) d A (g w)) := by
  intro Y Δ π m s x t e
  have l := Map.fst H Δ (id : U → U)
  exact exists_mem (m.term tg) (record_small d A (Term.snd H _ _) (t.comp l) (l.point e))

variable {W : X → State H k r}

theorem Knows.comp (d : Knows H Γ W) {π : Y → X} (m : Map H Δ Γ π) : Knows H Δ (W ∘ π) :=
  fun _ l => d _ (m.trans l)

theorem Knows.oracle (d : Knows H Γ W) : Oracle H Γ (fun w => lookup (W w)) := by
  intro Y Δ π m j q b c t e p _
  exact d _ m (Var.of_key j t p) e

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
include P D

theorem clause_small {s : X → Index H k r} {x : X → Axis H} (d : Knows H Γ W) (t : Var H Γ s) (e : Point H Γ x) :
    Def H Γ (fun w => clause A (W w) (s w) (x w)) := by
  letI := numOrder H
  exact t.split (P := fun w j => x w < (s w).target ∧ PTO.Fits (key (s w)) (x w) ∧
    InternalHull.Request (DiagramCode.language H A k r) (lookup (W w))
      (InternalHull.Price j (key (s w))) (x w) (s w).target)
    (fun j => Oracle.clause (num_lt H) P D d.oracle t.target j t.keyVar e)


#print axioms clause_small
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
