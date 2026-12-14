import OneYTruth.Gap.GOneReadBase

/-! Definability of the label order and the atom table on its closed old segment.
Ordinals at most ω are reserved for the anchors and are isolated in the label order. -/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}

theorem number_point {i : X → Num V} (h : Calc H Γ i) :
    Point H Γ (fun x => number H (i x)) :=
  Eval.useNum (H := H) (h.fst Axis.val)
    (S := fun z => number H z.2 = z.1.2)
    ((Def.eq (Term.snd _ nat) ((Term.snd Γ Axis.val).fst nat)).congr fun _ =>
      ⟨fun l => Axis.injective l,fun l => congrArg Axis.val l⟩)

theorem code_key {i : X → Num V} {q : X → Axis H}
    (h : Calc H Γ i) (t : Point H Γ q) (d : ∀ x, q x < a H) :
    KeyVar H Γ (fun x => key H (i x) (q x)) := by
  constructor
  · intro x l
    simp only [key, Pi.toLex_apply]
    split
    · intro z e
      obtain rfl := WithTop.coe_injective e
      exact (number_lt H _).trans (gamma_lt H)
    · intro z e
      obtain rfl := WithTop.coe_injective e
      exact d x
  intro l
  by_cases w : l = 0
  · simpa only [key, Pi.toLex_apply,if_pos w,place] using number_point h
  · simpa only [key, Pi.toLex_apply,if_neg w,place] using t

theorem point {i : X → Num V} (hi : E < a H) (list : Lists H g.val e) (p : Calc H Γ i) :
    Point H Γ (fun x => (e (i x)).val) :=
  Eval.read (u := fun _ => E) (g := fun _ => g) (e := fun _ => e)
    (fun _ => hi) (fun _ => list) (Term.const _) p

theorem def_L {x y : X → Num V} (hi : E < a H) (list : Lists H g.val e)
    (p : Calc H Γ x) (q : Calc H Γ y) :
    Def V Γ (fun w => L e (x w) (y w)) :=
  (Eval.axis_lt (Eval.constAxis (γ H)) (point hi list p)).and
    (Eval.axis_lt (point hi list p) (point hi list q))

theorem def_atom {i q x y : X → Num V} (hi : E < a H) (list : Lists H g.val e)
    (rep : RowMatrix.Represents H A T R)
    (t : Calc H Γ i) (u : Calc H Γ q) (p : Calc H Γ x) (v : Calc H Γ y) :
    Def V Γ (fun w => atom R N e (i w) (q w) (x w) (y w)) := by
  letI := numOrder H
  exact ((Eval.num_lt (Eval.constant H N) t).neg.congr (fun _ => not_lt)).and
    ((Eval.axis_lt (Eval.constAxis (γ H)) (point hi list u)).and
      (Def.edge rep 0 (code_key t (point hi list u) (fun w => (e _).property.trans_lt hi))
        (point hi list p) (point hi list v) (fun w => (e _).property.trans_lt hi)))

theorem projections {x : X → Num V} (P : PairGraph.Defines H A.pair)
    (t : Calc H Γ x) : Calc H Γ (fun w => A.left (x w)) ∧ Calc H Γ (fun w => A.right (x w)) := by
  let n := nat (V := V)
  let m := Map.fst Γ n
  let s := Eval.number H (Term.snd Γ n)
  constructor
  · have u : Def V (up Γ n) (fun w => ∃ v, A.pair w.2 v = x w.1) := by
      refine Def.existsNum H ?_
      intro Y Δ π a v l
      exact Eval.num_eq (Eval.op P (a.num s) (Eval.number H l)) ((m.trans a).num t)
    exact u.congr fun w => ⟨fun ⟨v,h⟩ => by dsimp only; rw [← h,A.left_pair],fun h =>
      ⟨_,(congrArg (fun u => A.pair u (A.right (x w.1))) h.symm).trans (A.pair_unpair _)⟩⟩
  · have u : Def V (up Γ n) (fun w => ∃ v, A.pair v w.2 = x w.1) := by
      refine Def.existsNum H ?_
      intro Y Δ π a v l
      exact Eval.num_eq (Eval.op P (Eval.number H l) (a.num s)) ((m.trans a).num t)
    exact u.congr fun w => ⟨fun ⟨v,h⟩ => by dsimp only; rw [← h,A.right_pair],fun h =>
      ⟨_,(congrArg (fun u => A.pair (A.left (x w.1)) u) h.symm).trans (A.pair_unpair _)⟩⟩

def lcode (A : Raw (Tests V)) (e : Num V ≃ Set.Iic E) (w : Num V) :=
  L e (A.left w) (A.right w)

def acode (A : Raw (Tests V)) (R : InternalHull.Rel 2 1 (Axis H)) (N : Num V)
    (e : Num V ≃ Set.Iic E) (w : Num V) :=
  atom R N e (A.left (A.left w)) (A.right (A.left w)) (A.left (A.right w)) (A.right (A.right w))

theorem codes (P : PairGraph.Defines H A.pair) (hi : E < a H)
    (list : Lists H g.val e) (rep : RowMatrix.Represents H A T R) (N : Num V) :
    Reals V (lcode A e) ∧ Reals V (acode A R N e) := by
  have t : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  obtain ⟨u,w⟩ := projections P t
  obtain ⟨i,q⟩ := projections P u
  obtain ⟨x,y⟩ := projections P w
  exact ⟨(def_L hi list u w).reals H, (def_atom (N := N) hi list rep i q x y).reals H⟩

theorem decode_l (A : Raw (Tests V)) (e : Num V ≃ Set.Iic E) (x y : Num V) :
    Sentence.decode (Tests V) (lcode A e) x y ↔ L e x y := by
  rw [Sentence.decode_eq A]
  simp [lcode,A.left_pair,A.right_pair]

theorem decode_a (A : Raw (Tests V)) (R : InternalHull.Rel 2 1 (Axis H)) (N : Num V)
    (e : Num V ≃ Set.Iic E) (i q x y : Num V) :
    (GOneCalc.reading A N (lcode A e) (acode A R N e)).R i q x y ↔ atom R N e i q x y := by
  change Sentence.decode (Tests V) _ (A.pair i q) (A.pair x y) ↔ _
  rw [Sentence.decode_eq A]
  simp [acode,A.left_pair,A.right_pair]


theorem induction (A : Raw (Tests V)) (hi : E < a H) (list : Lists H g.val e) :
    Induct (Reals V) (Sentence.decode (Tests V) (lcode A e)) := by
  rintro Y ⟨u,_,rfl⟩ step i
  by_contra no
  let fail := fun z : U => ∃ j : Num V, Graph.Entry V g.val j.val z ∧ ¬Mem V j.val u
  have d : Def V {id} fail := by
    refine Def.existsNum H ?_
    intro X Γ π m j a
    exact (Def.entry (Term.const _) a (m.term (show Term {id} (id : U → U) from .inl rfl))).and
      (Def.mem a (Term.const _)).neg
  obtain ⟨p,b,env,ctx,sem⟩ := d
  obtain ⟨q,l,f,σ,w,m⟩ := Def.unary (V := V) b env ctx H.height
  obtain ⟨s,law⟩ := Canonical.separate H _ l f σ
  rw [w] at law
  have iff (z : U) : Mem V z s ↔ Mem V z H.height ∧ fail z :=
    (law z).trans (and_congr Iff.rfl ((m z).trans (sem z)))
  have bd (x) := (e x).property.trans_lt hi
  have have_bad (j) (h : ¬Reduct.read V u j) : Mem V (e j).val.val s :=
    (iff _).mpr ⟨bd j,j,(list j _ (bd j)).mpr rfl,h⟩
  obtain ⟨z,hz,min⟩ := regular H s ⟨_,have_bad i no⟩
  obtain ⟨a,j,b,n⟩ := (iff _).mp hz
  obtain ⟨v,d,rfl⟩ := ((chart H).old _).mp a
  have eq := (list _ _ d).mp b
  apply n
  apply step j
  intro k less
  by_contra h
  have t := ((decode_l A e k j).mp less).2.trans_eq eq
  exact min _ t (have_bad k h)

end OmegaY.PTO.Gap.Thin.GOneRead
