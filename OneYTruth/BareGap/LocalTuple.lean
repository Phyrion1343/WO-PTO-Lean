import OneYTruth.BareGap.LocalCalc

/-! Controlled quantification over internal tuples, keys and coded bits. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open EdgeCode
open BoundedDef (up place place_val)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

section
variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)} {b : X → Axis H}

def TupleOf (H : HeadData V) (n : Num V) (g : Old V) (f : Tuple n (Axis H)) :=
  Graph.OnDomain V g.val n.val ∧ ∀ i : Ix n, Graph.Entry V g.val i.val.val (f i).val

structure TupleVar (H : HeadData V) (Γ : Set (X → U)) (n : X → Num V)
    (g : X → Old V) (f : ∀ x, Tuple (n x) (Axis H)) : Prop where
  term : Term H Γ (fun x => (g x).val)
  width : Term H Γ (fun x => (n x).val)
  rep : ∀ x, TupleOf H (n x) (g x) (f x)

theorem TupleVar.comp (t : TupleVar H Γ n g f) {π : Y → X} (m : Map H Δ Γ π) :
    TupleVar H Δ (n ∘ π) (g ∘ π) (fun y => f (π y)) :=
  ⟨m.term t.term,m.term t.width,fun _ => t.rep _⟩

theorem TupleVar.coded (t : TupleVar H Γ n g f) (x : X) : Coded H (n x) (f x) :=
  ⟨g x,t.rep x⟩

theorem TupleVar.atIndex (t : TupleVar H Γ n g f) (i : Term H Γ (fun x => (u x).val.val)) :
    Point H Γ (fun x => f x (u x)) := by
  apply (Def.entry (t.term.fst Axis.val) (i.fst Axis.val) (Term.snd H _ Axis.val)).congr
  exact fun z => ⟨fun h => Axis.injective ((t.rep z.1).1.single ((t.rep z.1).2 _) h),
    fun e => e ▸ (t.rep z.1).2 _⟩

variable (ord : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)
namespace Def
include ord

theorem ix {P : ∀ x, Ix (n x) → Prop}
    (tn : Term H Γ (fun x => (n x).val))
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ y : ∀ z, Ix (n (π z)), Term H Θ (fun z => (y z).val.val) →
      Def H Θ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) := by
  refine allFiber (numbers H) (fun x (i : Ix (n x)) => i.val) ?_ p
  apply (mem (Term.snd H Γ nat) (tn.fst nat)).congr
  intro z
  rw [← ord z.2 (n z.1)]
  exact ⟨fun l => ⟨⟨_,l⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ i.property⟩

theorem forms {P : ∀ x, Form k (n x) → Prop}
    (tn : Term H Γ (fun x => (n x).val))
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ y : ∀ z, Form k (n (π z)), (∀ i, Term H Θ (fun z =>
        (DiagramCode.index (n (π z)) (y z i)).val)) →
      Def H Θ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) := by
  refine vectors (numbers H) (fun x => DiagramCode.index (n x)) ?_ p
  apply (mem (tn.fst nat) (Term.snd H Γ nat)).neg.congr
  intro z
  rw [← ord (n z.1) z.2,not_lt]
  constructor
  · intro l
    rcases l.lt_or_eq with a|e
    · exact ⟨some ⟨_,a⟩,rfl⟩
    exact ⟨none,e.symm⟩
  exact fun ⟨i,e⟩ => e ▸ DiagramCode.index_le _ i

theorem some_tuple {P : ∀ x, Tuple (n x) (Axis H) → Prop}
    (tn : Term H Γ (fun x => (n x).val))
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ {u : Z → Old V} {y : ∀ z, Tuple (n (π z)) (Axis H)},
      TupleVar H Θ (n ∘ π) u y → Def H Θ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∃ y, Coded H (n x) y ∧ P x y) := by
  let F := fun x => {u : Old V × Tuple (n x) (Axis H) // TupleOf H (n x) u.1 u.2}
  have adm : Def H (up Γ (old (V := V))) (fun z => ∃ y : F z.1, y.val.1 = z.2) := by
    have a : Val.Bounded.Clean 8 := by unfold Val.Bounded.Clean; omega
    have b : Val.Bounded.Clean 9 := by unfold Val.Bounded.Clean; omega
    have c : Val.Bounded.Clean 10 := by unfold Val.Bounded.Clean; omega
    let σ := fun i (z : X × Old V) => if i = 8 then H.height else
      if i = 9 then z.2.val else (n z.1).val
    have ok (i : ℕ) : Term H (up Γ (old (V := V))) (σ i) := by
      unfold σ
      split_ifs
      · exact Term.const H .height
      · exact Term.snd H _ _
      exact tn.fst _
    apply (apply (Val.Bounded.graph_small a b c) σ ok).congr
    intro z
    refine (Val.Bounded.graph_real a b c).trans ((BoundedDef.Def.tuple_iff ord H z.2 (n z.1)).trans ?_)
    constructor
    · exact fun ⟨f,h⟩ => ⟨⟨(z.2,f),h⟩,rfl⟩
    exact fun ⟨y,e⟩ => ⟨y.val.2,e ▸ y.property⟩
  have q : Def H Γ (fun x => ∃ y : F x, P x y.val.2) := by
    refine exFiber (olds H) (fun x (y : F x) => y.val.1) adm ?_
    intro Z Θ π m y t
    exact p π m (u := fun z => (y z).val.1) (y := fun z => (y z).val.2)
      ⟨t,m.term tn,fun z => (y z).property⟩
  apply q.congr
  exact fun _ => ⟨fun ⟨y,h⟩ => ⟨y.val.2,⟨y.val.1,y.property⟩,h⟩,
    fun ⟨y,⟨u,d⟩,h⟩ => ⟨⟨(u,y),d⟩,h⟩⟩

end Def
end
open RowMatrix
structure KeyVar (H : HeadData V) (Γ : Set (X → U)) (q : X → Key k (Axis H)) : Prop where
  valid : ∀ x i, ValidDigit H (q x i)
  part : ∀ i, Point H Γ (fun x => place H (q x i))

variable {q w : X → Key k (Axis H)} {b c : X → Axis H}
theorem KeyVar.comp (t : KeyVar H Γ q) {π : Y → X} (m : Map H Δ Γ π) :
    KeyVar H Δ (q ∘ π) :=
  ⟨fun _ => t.valid _,fun i => m.point (t.part i)⟩

theorem Def.constProp (H : HeadData V) (P : Prop) : Def H Γ (fun _ => P) := by
  have t := Def.eq (Γ := Γ) (Term.const H .height) (Term.const H .height)
  by_cases p : P
  · exact t.congr fun _ => iff_of_true rfl p
  exact t.neg.congr fun _ => iff_of_false (fun l => l rfl) p

theorem KeyVar.earlier (t : KeyVar H Γ q) (s : KeyVar H Γ w) (i j : Fin r) :
    Def H Γ (fun x => InternalHull.Price i (q x) < InternalHull.Price j (w x)) := by
  have lt (u : Fin k) : Def H Γ (fun x => q x u < w x u) := by
    apply (Eval.axis_lt (t.part u) (s.part u)).congr
    intro x
    rw [Axis.lt_iff,place_val,place_val]
    exact DiagramCode.mark_lt (t.valid _ _) _
  have eq (u : Fin k) : Def H Γ (fun x => q x u = w x u) := by
    apply (Eval.axis_eq (t.part u) (s.part u)).congr
    intro x
    rw [← Axis.injective.eq_iff,place_val,place_val]
    exact ⟨mark_inj (t.valid _ _) (s.valid _ _),congrArg _⟩
  have p := Def.any H (Γ := Γ) (fun u : Fin k =>
    (Def.finite H (fun l : Set.Iio u => eq l.val)).and (lt u))
  apply ((Def.constProp H (i < j)).or
    ((Def.constProp H (i = j)).and p)).congr
  intro x
  rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun u => and_congr ?_ Iff.rfl))
  exact ⟨fun h l b => h ⟨l,b⟩,fun h l => h _ l.property⟩

variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)}

theorem TupleVar.key (t : TupleVar H Γ n g f)
    (h : ∀ i, Term H Γ (fun x => (DiagramCode.index (n x) (s x i)).val)) :
    KeyVar H Γ (fun x => value (s x) (f x)) := by
  refine ⟨fun x => DiagramCode.valid (TupleCode.below (t.coded x)) _,fun i => ?_⟩
  have ht := (h i).fst (Axis.val (M := H))
  have ty := Term.snd H Γ (Axis.val (M := H))
  apply (((Def.eq ht (t.width.fst _)).and (Def.eq (Term.const H .height) ty)).or
    (Def.entry (t.term.fst _) ht ty)).congr
  rintro ⟨x,y⟩
  change ((DiagramCode.index (n x) (s x i)).val = (n x).val ∧ H.height = y.val ∨
    Graph.Entry V (g x).val (DiagramCode.index (n x) (s x i)).val y.val) ↔
    place H (InternalHull.value (s x) (f x) i) = y
  rw [InternalHull.value,Pi.toLex_apply]
  cases s x i with
  | none =>
    have no : ¬Graph.Entry V (g x).val (n x).val y.val :=
      fun e => irreflexive H _ ((t.rep x).1.domain e)
    simp only [DiagramCode.index,no,true_and,or_false]
    change (a H).val = y.val ↔ a H = y
    exact Axis.injective.eq_iff
  | some j =>
    have ne : j.val.val ≠ (n x).val := fun e => j.property.ne (Subtype.ext e)
    simp only [DiagramCode.index,ne,false_and,false_or]
    exact ⟨fun e => Axis.injective ((t.rep x).1.single ((t.rep x).2 _) e),
      fun e => e ▸ (t.rep x).2 _⟩

theorem Def.bit (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    {d : X → Num V} {v : ∀ x, Option (Ix (n x))}
    (j : Fin r) (code : Term H Γ (fun x => (d x).val))
    (h : ∀ i, Term H Γ (fun x => (DiagramCode.index (n x) (s x i)).val))
    (ti : Term H Γ (fun x => (u x).val.val))
    (ty : Term H Γ (fun x => (DiagramCode.index (n x) (v x)).val)) :
    Def H Γ (fun x => Digit A (d x) (DiagramCode.addr A j (s x) (u x) (v x)) = A.zero) := by
  have m := Eval.op P (Eval.number H ti) (Eval.op P (Eval.number H ty)
    (Eval.constant H (A.pair (Sentence.num A j.val) A.zero)))
  have a := Eval.cons P (a := fun i x => DiagramCode.index (n x) (s x i))
    (fun i => Eval.number H (h i)) m
  exact Eval.num_eq (Eval.op D (Eval.number H code) a) (Eval.constant H _)
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
