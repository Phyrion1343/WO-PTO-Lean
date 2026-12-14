import OneYTruth.Gap.BoundedTuple

/-!
# Evaluation of a variable key against a represented table

The height is reserved for the top marker. All ordinary key digits
of realized vertices are strictly below the height. Thus an actual
key can be compared and looked up by the same list of set parameters.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

open RowMatrix
def place (H : HeadData V) : WithTop (Axis H) → Axis H
  | ⊤ => a H
  | (x : Axis H) => x

theorem place_val (H : HeadData V) (x : WithTop (Axis H)) :
    (place H x).val = mark H x := by cases x <;> rfl

structure KeyVar (H : HeadData V) (Γ : Set (X → U)) (q : X → Key k (Axis H)) : Prop where
  valid : ∀ x i, ValidDigit H (q x i)
  part : ∀ i, Point H Γ (fun x => place H (q x i))

variable {q w : X → Key k (Axis H)} {b c : X → Axis H}
theorem KeyVar.comp (t : KeyVar H Γ q) {π : Y → X} (m : Map Δ Γ π) :
    KeyVar H Δ (q ∘ π) :=
  ⟨fun _ => t.valid _,fun i => m.point (t.part i)⟩

theorem Def.constProp (u : U) (P : Prop) : Def V Γ (fun _ => P) := by
  have t := Def.eq (V := V) (Γ := Γ) (Term.const u) (Term.const u)
  by_cases p : P
  · exact t.congr fun _ => iff_of_true rfl p
  exact t.neg.congr fun _ => iff_of_false (fun l => l rfl) p

theorem KeyVar.earlier (t : KeyVar H Γ q) (s : KeyVar H Γ w) (i j : Fin r) :
    Def V Γ (fun x => InternalHull.Price i (q x) < InternalHull.Price j (w x)) := by
  have lt (u : Fin k) : Def V Γ (fun x => q x u < w x u) := by
    apply (Eval.axis_lt (t.part u) (s.part u)).congr
    intro x
    rw [Axis.lt_iff,place_val,place_val]
    exact DiagramCode.mark_lt (t.valid _ _) _
  have eq (u : Fin k) : Def V Γ (fun x => q x u = w x u) := by
    apply (Eval.axis_eq (t.part u) (s.part u)).congr
    intro x
    rw [← Axis.injective.eq_iff,place_val,place_val]
    exact ⟨mark_inj (t.valid _ _) (s.valid _ _),congrArg _⟩
  have p := Def.any H.height (V := V) (Γ := Γ) (fun u : Fin k =>
    (Def.finite H.height (fun l : Set.Iio u => eq l.val)).and (lt u))
  apply ((Def.constProp H.height (i < j)).or
    ((Def.constProp H.height (i = j)).and p)).congr
  intro x
  rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun u => and_congr ?_ Iff.rfl))
  exact ⟨fun h l b => h ⟨l,b⟩,fun h l => h _ l.property⟩

theorem Def.entryAxis {t : X → U} (u : Term Γ t) (l : U) (p : Point H Γ b) :
    Def V Γ (fun x => Graph.Entry V (t x) l (b x).val) :=
  Eval.useAxis p (Def.entry (u.fst Axis.val) (Term.const l) (Term.snd _ Axis.val))

theorem Def.edge (rep : RowMatrix.Represents H A T R) (j : Fin r) (t : KeyVar H Γ q)
    (l : Point H Γ b) (e : Point H Γ c) (lt : ∀ x, b x < a H) :
    Def V Γ (fun x => R (InternalHull.Price j (q x)) (b x) (c x)) := by
  let m := Map.fst Γ (id : U → U)
  let u := Term.snd Γ (id : U → U)
  have recd := (entryAxis u (num A k) (m.point l)).and
    ((entryAxis u (num A (k+1)) (m.point e)).and
      (finite H.height fun i => entryAxis u (num A i.val) (m.point (t.part i))))
  apply (recd.exIn (Term.const (T j)) (fun _ _ =>
      ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩) H.height).congr
  intro x
  rw [rep j (q x) _ _ (lt x) (t.valid x)]
  simp only [record,Read,comp_apply,id_eq,place_val]

variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)}

theorem TupleVar.key (t : TupleVar H Γ n g f)
    (h : ∀ i, Term Γ (fun x => (DiagramCode.index (n x) (s x i)).val)) :
    KeyVar H Γ (fun x => value (s x) (f x)) := by
  refine ⟨fun x => DiagramCode.valid (TupleCode.below (t.coded x)) _,fun i => ?_⟩
  have ht := (h i).fst (Axis.val (M := H))
  have ty := Term.snd Γ (Axis.val (M := H))
  apply (((Def.eq ht (t.width.fst _)).and (Def.eq (Term.const H.height) ty)).or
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
    (j : Fin r) (code : Term Γ (fun x => (d x).val))
    (h : ∀ i, Term Γ (fun x => (DiagramCode.index (n x) (s x i)).val))
    (ti : Term Γ (fun x => (u x).val.val))
    (ty : Term Γ (fun x => (DiagramCode.index (n x) (v x)).val)) :
    Def V Γ (fun x => Digit A (d x) (DiagramCode.addr A j (s x) (u x) (v x)) = A.zero) := by
  have m := Eval.op P (Eval.number H ti) (Eval.op P (Eval.number H ty)
    (Eval.constant H (A.pair (Sentence.num A j.val) A.zero)))
  have a := Eval.cons P (a := fun i x => DiagramCode.index (n x) (s x i))
    (fun i => Eval.number H (h i)) m
  exact Eval.num_eq (Eval.op D (Eval.number H code) a) (Eval.constant H _)

#print axioms Def.edge
#print axioms TupleVar.key
#print axioms Def.bit
end OmegaY.PTO.Gap.Thin.BoundedDef
