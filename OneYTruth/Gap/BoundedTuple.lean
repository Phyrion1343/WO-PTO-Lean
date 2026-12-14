import OneYTruth.Gap.BoundedFiber

/-!
# Definable quantification over graph-coded tuples

Only old graphs are admitted, and their images must lie below the old
height. No external enumerability of a nonstandard segment is used.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)} {b : X → Axis H}

def TupleOf (H : HeadData V) (n : Num V) (g : Old V) (f : Tuple n (Axis H)) :=
  Graph.OnDomain V g.val n.val ∧ ∀ i : Ix n, Graph.Entry V g.val i.val.val (f i).val

structure TupleVar (H : HeadData V) (Γ : Set (X → U)) (n : X → Num V)
    (g : X → Old V) (f : ∀ x, Tuple (n x) (Axis H)) : Prop where
  term : Term Γ (fun x => (g x).val)
  width : Term Γ (fun x => (n x).val)
  rep : ∀ x, TupleOf H (n x) (g x) (f x)

theorem TupleVar.comp (t : TupleVar H Γ n g f) {π : Y → X} (m : Map Δ Γ π) :
    TupleVar H Δ (n ∘ π) (g ∘ π) (fun y => f (π y)) :=
  ⟨m.term t.term,m.term t.width,fun _ => t.rep _⟩

theorem TupleVar.coded (t : TupleVar H Γ n g f) (x : X) : Coded H (n x) (f x) :=
  ⟨g x,t.rep x⟩

theorem TupleVar.atIndex (t : TupleVar H Γ n g f) (i : Term Γ (fun x => (u x).val.val)) :
    Point H Γ (fun x => f x (u x)) := by
  apply (Def.entry (t.term.fst Axis.val) (i.fst Axis.val) (Term.snd _ Axis.val)).congr
  exact fun z => ⟨fun h => Axis.injective ((t.rep z.1).1.single ((t.rep z.1).2 _) h),
    fun e => e ▸ (t.rep z.1).2 _⟩

variable (ord : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)
namespace Def
include ord

theorem ix {P : ∀ x, Ix (n x) → Prop}
    (tn : Term Γ (fun x => (n x).val)) (H : HeadData V)
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : ∀ z, Ix (n (π z)), Term Θ (fun z => (y z).val.val) →
      Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) := by
  refine allFiber (numbers H) (fun x (i : Ix (n x)) => i.val) ?_ p
  apply (mem (Term.snd Γ nat) (tn.fst nat)).congr
  intro z
  rw [← ord z.2 (n z.1)]
  exact ⟨fun l => ⟨⟨_,l⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ i.property⟩

theorem forms {P : ∀ x, Form k (n x) → Prop}
    (tn : Term Γ (fun x => (n x).val)) (H : HeadData V)
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : ∀ z, Form k (n (π z)), (∀ i, Term Θ (fun z =>
        (DiagramCode.index (n (π z)) (y z i)).val)) →
      Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) := by
  refine vectors (numbers H) (fun x => DiagramCode.index (n x)) ?_ p
  apply (mem (tn.fst nat) (Term.snd Γ nat)).neg.congr
  intro z
  rw [← ord (n z.1) z.2,not_lt]
  constructor
  · intro l
    rcases l.lt_or_eq with a|e
    · exact ⟨some ⟨_,a⟩,rfl⟩
    exact ⟨none,e.symm⟩
  exact fun ⟨i,e⟩ => e ▸ DiagramCode.index_le _ i

theorem tuple_iff (H : HeadData V) (g : Old V) (n : Num V) :
    Val.Bounded.GraphOn V H.height g.val n.val ↔
      ∃ f, TupleOf H n g f := by
  constructor
  · rintro ⟨dom,low⟩
    have choose (i : Ix n) : ∃ y : Axis H, Graph.Entry V g.val i.val.val y.val := by
      obtain ⟨z,h,_⟩ := dom.2 _ ((ord i.val n).mp i.property)
      exact ⟨⟨z,.inl (low _ _ h)⟩,h⟩
    choose f hf using choose
    exact ⟨f,dom,hf⟩
  rintro ⟨f,dom,hf⟩
  refine ⟨dom,fun i y l => ?_⟩
  have m := dom.domain l
  have nm : Mem V i H.omega := (γ H).ord.1 _ (number_lt H n) _ m
  let j : Ix n := ⟨⟨i,(H.numbers _).mpr nm⟩,(ord _ _).mpr m⟩
  rw [dom.single l (hf j)]
  exact TupleCode.below (H := H) (f := f) ⟨g,dom,hf⟩ j

theorem some_tuple {P : ∀ x, Tuple (n x) (Axis H) → Prop}
    (tn : Term Γ (fun x => (n x).val))
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ {u : Z → Old V} {y : ∀ z, Tuple (n (π z)) (Axis H)},
      TupleVar H Θ (n ∘ π) u y → Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∃ y, Coded H (n x) y ∧ P x y) := by
  let F := fun x => {u : Old V × Tuple (n x) (Axis H) // TupleOf H (n x) u.1 u.2}
  have adm : Def V (up Γ (BoundedDef.old (V := V))) (fun z => ∃ y : F z.1, y.val.1 = z.2) := by
    have a : Val.Bounded.Clean 8 := by unfold Val.Bounded.Clean; omega
    have b : Val.Bounded.Clean 9 := by unfold Val.Bounded.Clean; omega
    have c : Val.Bounded.Clean 10 := by unfold Val.Bounded.Clean; omega
    let σ := fun i (z : X × Old V) => if i = 8 then H.height else
      if i = 9 then z.2.val else (n z.1).val
    have ok (i : ℕ) : Term (up Γ (BoundedDef.old (V := V))) (σ i) := by
      unfold σ
      split_ifs
      · exact Term.const _
      · exact Term.snd _ _
      exact tn.fst _
    apply (apply (Val.Bounded.graph_small a b c) σ ok).congr
    intro z
    refine (Val.Bounded.graph_real a b c).trans ((tuple_iff ord H z.2 (n z.1)).trans ?_)
    constructor
    · exact fun ⟨f,h⟩ => ⟨⟨(z.2,f),h⟩,rfl⟩
    exact fun ⟨y,e⟩ => ⟨y.val.2,e ▸ y.property⟩
  have q : Def V Γ (fun x => ∃ y : F x, P x y.val.2) := by
    refine exFiber (olds H) (fun x (y : F x) => y.val.1) adm ?_
    intro Z Θ π m y t
    exact p π m (u := fun z => (y z).val.1) (y := fun z => (y z).val.2)
      ⟨t,m.term tn,fun z => (y z).property⟩
  apply q.congr
  exact fun _ => ⟨fun ⟨y,h⟩ => ⟨y.val.2,⟨y.val.1,y.property⟩,h⟩,
    fun ⟨y,⟨u,d⟩,h⟩ => ⟨⟨(u,y),d⟩,h⟩⟩

end Def
#print axioms Def.some_tuple
end OmegaY.PTO.Gap.Thin.BoundedDef
