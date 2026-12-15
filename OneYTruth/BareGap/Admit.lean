import OneYTruth.BareGap.Answers
import OneYTruth.Gap.GOneRead

/-! Arithmetic closure under bounded definitions in the ambient model. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}


variable {f g : X → Num V}

theorem test_def (h : BareRun.Named H) (t : ℕ) (x : Term Γ (fun i => (f i).val))
    (y : Term Γ (fun i => (g i).val)) :
    Def V Γ (fun i => Tests V t (f i) (g i)) := by
  let b := BareRun.formula t
  let σ := fun i (w : X) => if i = 0 then NatPlus.wObj H else
    if i = 1 then OldInduction.old H (f w) else OldInduction.old H (g w)
  have l (i) : Term Γ (fun w => (σ i w).val) := by
    unfold σ
    split_ifs
    · exact Term.const _
    · exact x
    exact y
  apply (Def.head H (b.small 0 1 2) σ l).congr
  intro w
  exact (b.read _ _ _).trans (h.ok _ _ _)

theorem test_calc (h : BareRun.Named H) (t : ℕ) (x : Calc H Γ f) (y : Calc H Γ g) :
    Def V Γ (fun i => Tests V t (f i) (g i)) :=
  Eval.useNum x (Eval.useNum (H := H) (y.fst nat)
    (test_def h t ((Term.snd Γ nat).fst nat) (Term.snd _ _)))

theorem real_calc {p : Num V → Prop} (x : Calc H Γ f) (q : Reals V p) :
    Def V Γ (fun i => p (f i)) := by
  obtain ⟨v,_,rfl⟩ := q
  exact Eval.useNum x (Def.mem (Term.snd Γ nat) (Term.const v))

theorem subst_def {p : Num V → Prop} (x : Calc H Γ f) (q : Def V {nat} p) :
    Def V Γ (fun i => p (f i)) := real_calc x (q.reals H)

theorem subst_calc {p : Num V → Num V} (x : Calc H Γ f) (q : Calc H {nat} p) :
    Calc H Γ (fun i => p (f i)) := by
  refine Eval.useNum (H := H) (x.fst nat) (S := fun w => p w.2 = w.1.2) ?_
  refine Def.comp (Δ := up (up Γ nat) nat) (P := fun v : Num V × Num V => p v.1 = v.2) q
    (fun w : (X × Num V) × Num V => (w.2,w.1.2)) ?_
  rintro _ (rfl|⟨⟨_,rfl⟩,rfl⟩)
  · exact (Term.snd Γ nat).fst nat
  exact Term.snd _ _

theorem bin_def {p : Num V → Num V → Prop} (P : PairGraph.Defines H A.pair)
    (h : ∀ {f g : Num V → Num V}, Calc H {nat} f → Calc H {nat} g →
      Def V {nat} (fun i => p (f i) (g i))) (u : Calc H Γ f) (v : Calc H Γ g) :
    Def V Γ (fun i => p (f i) (g i)) := by
  obtain ⟨l,r⟩ := GOneRead.projections P (show Calc H {nat} (id : Num V → Num V) from
    Eval.number H (.inl rfl))
  exact (subst_def (Eval.op P u v) (h l r)).congr fun _ =>
    by simp only [id_eq,A.left_pair,A.right_pair]

structure Arithmetic (H : HeadData V) (A : Raw (Tests V)) where
  names : BareRun.Named H
  nums : letI := numOrder H; KeyDecode.Numbers A
  pairs : PairGraph.Defines H A.pair
  digits : PairGraph.Defines H (Digit A)

noncomputable def arithmetic (g : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) (law : PA.PairLaw A (PA.numbers A))
    (mix : NatPlus.Mixed H A) : Arithmetic H A := by
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  let F := g.frame
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  exact ⟨g,h,P,D⟩

namespace Arithmetic
variable (C : Arithmetic H A)
open Geo

noncomputable def model (C : Arithmetic H A) : letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    Geo.Model (Num V) := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  let h := C.nums
  exact {
    set := Def V {nat}
    fn := Calc H {nat}
    S := A.S
    zero := fun i => le_of_not_gt (fun t => h.zero _ ((h.agree _ _).mpr t))
    next := fun i j => (not_lt (a := j) (b := A.S i)).symm.trans
      (not_congr (h.lt_succ i j) |>.trans not_le)
    ind := by
      intro p b z step
      apply C.names.frame.induction p (b.reals H)
      intro i prev
      rcases h.pred i with rfl|⟨x,rfl⟩
      · exact z
      exact step x (prev _ ((h.agree _ _).mpr (h.step x)))
    ident := Eval.number H (.inl rfl)
    const := Eval.constant H
    succ := by
      intro f a
      exact (test_calc C.names Raw.succIndex (a.fst nat)
        (Eval.number H (Term.snd _ _))).congr fun _ => (A.succ_graph _ _).trans eq_comm
    comp := fun a b => subst_calc b a
    subst := fun a b => subst_def b a
    conj := fun a b => a.and b
    neg := fun a => a.neg
    le := fun a b => (Eval.num_lt b a).neg.congr fun _ => not_lt
    proj := fun {p} b => (bin_def (p := p) C.pairs b
      ((show Calc H {nat} (id : Num V → Num V) from Eval.number H (.inl rfl)).fst nat)
      (Eval.number H (Term.snd _ _))).ex (BoundedDef.numbers H)
    graph := fun {u} b => bin_def (p := fun x y => u x = y) C.pairs b
      ((show Calc H {nat} (id : Num V → Num V) from Eval.number H (.inl rfl)).fst nat)
      (Eval.number H (Term.snd _ _))
    pair := A.pair
    left := A.left
    right := A.right
    pair_fn := fun x y => Eval.op C.pairs x y
    left_fn := (GOneRead.projections C.pairs (show Calc H {nat} (id : Num V → Num V) from
      Eval.number H (.inl rfl))).1
    right_fn := (GOneRead.projections C.pairs (show Calc H {nat} (id : Num V → Num V) from
      Eval.number H (.inl rfl))).2
    fst := A.left_pair
    snd := A.right_pair
    atIndex := Digit A
    index_fn := fun i j => Eval.op C.digits i j
    append := fun c n x => (A.append c n x).imp fun _ h' =>
      ⟨h'.1,fun i a => h'.2 i ((h.agree _ _).mpr a)⟩
  }

noncomputable def raw (C : Arithmetic H A) : letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    RawModel (Tests V) := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  refine ⟨A,C.model,rfl,rfl,rfl,funext fun i => funext fun j => propext (C.nums.agree i j),
    ?_,fun t _ _ a b => test_calc C.names t a b,rfl,rfl,fun _ _ => rfl⟩
  intro c f g a b
  exact (test_calc C.names (Raw.runIndex c) a b).congr fun _ => A.graph _ _ _

end Arithmetic
#print axioms arithmetic
#print axioms Arithmetic.raw

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
