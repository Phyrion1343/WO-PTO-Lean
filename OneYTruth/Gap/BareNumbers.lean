import OneYTruth.Gap.HeadRec

/-!
# The arithmetic determined by the named ω

Zero and successor are objects of the transitive head, uniquely
determined by its membership relation. The least inductive set axiom
applied to a bounded separation instance proves induction for each
pure formula of the head. In particular, the natural numbers, recursion
and both arithmetic operations below require only HeadData.
-/
namespace OmegaY.PTO.Gap.Thin.BareNumbers
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function NatPlus
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OldInduction (old_inj)
open HeadRec (Computed functional_matrix prepare functional_real defines)

variable {U : Type} {V : ℕ → U → U → Prop}
  (H : HeadData V)

local notation "ι" => OldInduction.old H

structure Naturals (H : HeadData V) where
  zero : Num V
  S : Num V → Num V
  zero_spec : ∀ x, Index.Zero (part V) (OldInduction.old H x) ↔ x = zero
  succ_spec : ∀ x y, Check.Succ (part V) (OldInduction.old H x) (OldInduction.old H y) ↔ y = S x
  zero_min : ∀ x : Num V, ¬ Mem V x.val zero.val
  cut : ∀ i j : Num V, ¬ Mem V j.val (S i).val ↔ Mem V i.val j.val
  pred : ∀ i, i = zero ∨ ∃ j, S j = i

theorem init : ∃ z : Num V, ∀ x, Index.Zero (part V) (ι x) ↔ x = z := by
  obtain ⟨z,m,empty⟩ := H.omega_head.1.1
  obtain ⟨i,rfl⟩ := NatPlus.numbers H z m
  exact ⟨i,fun x => ⟨fun l => old_inj H
    (Image.ext H.model fun t => iff_of_false (l t) (empty t)),fun e => e.symm ▸ empty⟩⟩

theorem successors (i : Num V) : ∃ j, ∀ y, Check.Succ (part V) (ι i) (ι y) ↔ y = j := by
  obtain ⟨z,m,s⟩ := H.omega_head.1.2 (ι i) (NatPlus.mem H i)
  obtain ⟨j,rfl⟩ := NatPlus.numbers H z m
  exact ⟨j,fun y => ⟨fun l => old_inj H
    (Image.ext H.model fun t => (l t).trans (s t).symm),fun e => e.symm ▸ s⟩⟩

theorem unary_induction (z : Num V) (S : Num V → Num V)
    (zero : Index.Zero (part V) (ι z))
    (succ : ∀ i, Check.Succ (part V) (ι i) (ι (S i)))
    (P : Num V → Prop) (r : Reals V P) (base : P z)
    (step : ∀ i, P i → P (S i)) : ∀ i, P i := by
  obtain ⟨b,real,e⟩ := r
  have matchP (i : Num V) : Mem V i.val b ↔ P i := Iff.of_eq (congrFun e i)
  have ind : Head.Inductive V b := by
    refine ⟨⟨z.val,(matchP _).mpr base,fun t l => zero ⟨t,H.closed (H.num_old z) l⟩ l⟩,?_⟩
    intro x m
    let i : Num V := ⟨x,real x m⟩
    refine ⟨(S i).val,(matchP _).mpr (step i ((matchP _).mp m)),fun t => ?_⟩
    constructor
    · intro l
      have q := (succ i ⟨t,H.closed (H.num_old (S i)) l⟩).mp l
      exact q.imp_right (congrArg Subtype.val)
    · rintro (l|rfl)
      · exact (succ i ⟨t,H.closed (H.num_old i) l⟩).mpr (.inl l)
      · exact (succ i _).mpr (.inr rfl)
  exact fun i => (matchP i).mp (H.least.2 b ind i.val ((H.numbers _).mp i.property))

theorem predecessors (z : Num V) (S : Num V → Num V)
    (zero : ∀ x, Index.Zero (part V) (ι x) ↔ x = z)
    (succ : ∀ x y, Check.Succ (part V) (ι x) (ι y) ↔ y = S x) :
    ∀ i, i = z ∨ ∃ j, S j = i := by
  let P := fun i => i = z ∨ ∃ j, S j = i
  let p := alt (Index.zero 0) (bounded 1 2 (Check.succOf 1 0))
  have m : Matrix false p := Val.alt_matrix (Val.empty_matrix _) (.bd _ _ (by decide) (Pure.succ_matrix _ _))
  have spec (i : Num V) :
      p.Real (part V) (fun _ => True) (update (fun _ => wObj H) 0 (ι i))
        (fun _ _ => False) ↔ P i := by
    unfold p
    rw [real_alt,Index.zero_real,
      PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [wObj])]
    refine or_congr (by simpa using zero i) (exists_congr fun j => ?_)
    rw [Check.succ_real]
    simp (disch := decide) only [update_self,update_of_ne]
    exact (succ j i).trans eq_comm
  exact unary_induction H z S ((zero z).mpr rfl) (fun i => (succ _ _).mpr rfl)
    P (HeadRec.collect H p m _ P spec) (.inl rfl) (fun i _ => .inr ⟨i,rfl⟩)

theorem exists_naturals : Nonempty (Naturals H) := by
  letI := numOrder H
  obtain ⟨z,zero⟩ := init H
  choose S succ using successors H
  refine ⟨⟨z,S,zero,succ,fun x => (zero z).mpr rfl (ι x),?_,predecessors H z S zero succ⟩⟩
  intro i j
  have e : j < S i ↔ j < i ∨ j = i :=
    ((succ i (S i)).mpr rfl (ι j)).trans (or_congr Iff.rfl (old_inj H).eq_iff)
  change ¬j < S i ↔ i < j
  rw [e,← le_iff_lt_or_eq,not_le]

noncomputable def numbers : Naturals H := Classical.choice (exists_naturals H)

variable (N : Naturals H)

theorem induction (p : Formula) (m : Matrix false p) (σ : ℕ → Old V) (P : Num V → Prop)
    (spec : ∀ i, p.Real (part V) (fun _ => True) (update σ 0 (ι i))
      (fun _ _ => False) ↔ P i)
    (base : P N.zero) (step : ∀ i, P i → P (N.S i)) : ∀ i, P i :=
  unary_induction H N.zero N.S ((N.zero_spec _).mpr rfl) (fun i => (N.succ_spec i _).mpr rfl)
    P (HeadRec.collect H p m σ P spec) base step

namespace Naturals
variable {H}
theorem positive (i : Num V) : Mem V i.val (N.S i).val :=
  ((N.succ_spec _ _).mpr rfl (ι i)).mpr (.inr rfl)

theorem ne_zero (i : Num V) : N.S i ≠ N.zero :=
  fun e => N.zero_min i (e ▸ N.positive i)

theorem inj : Injective N.S := by
  letI := numOrder H
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => (N.cut j i).mpr l (e ▸ N.positive i))
    (le_of_not_gt fun l => (N.cut i j).mpr l (e.symm ▸ N.positive j))

end Naturals

variable (O : Ops (Old V))

include N in
theorem computed_zero (a v : Num V) :
    Computed H O a N.zero v ↔ O.start (ι a) (ι v) := by
  constructor
  · rintro ⟨s,l,g⟩
    rcases g _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,l⟩ with t|⟨j,m,_,_,d,_⟩
    · exact t.2
    obtain ⟨u,rfl⟩ := NatPlus.numbers H j m
    exact (N.ne_zero u ((N.succ_spec u _).mp d).symm).elim
  · intro b
    obtain ⟨s,c⟩ := NatPlus.singleton H.model (ι N.zero) (ι v)
    refine ⟨s,(c _ _).mpr ⟨rfl,rfl⟩,?_⟩
    rintro x y ⟨_,_,l⟩
    obtain ⟨rfl,rfl⟩ := (c x y).mp l
    exact .inl ⟨(N.zero_spec _).mpr rfl,b⟩

include N in
theorem computed_step (a i v : Num V) :
    Computed H O a (N.S i) v ↔ ∃ u, Computed H O a i u ∧ O.next (ι a) (ι u) (ι v) := by
  constructor
  · rintro ⟨s,l,g⟩
    rcases g _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,l⟩ with t|⟨j,m,u,n,d,e,b⟩
    · exact (N.ne_zero i ((N.zero_spec _).mp t.1)).elim
    obtain ⟨j,rfl⟩ := NatPlus.numbers H j m
    obtain ⟨u,rfl⟩ := NatPlus.numbers H u n
    have eq := N.inj ((N.succ_spec j _).mp d)
    subst j
    exact ⟨u,⟨s,e,g⟩,b⟩
  · rintro ⟨u,⟨s,l,g⟩,t⟩
    obtain ⟨s',c⟩ := NatPlus.extend H.model s (ι (N.S i)) (ι v)
    refine ⟨s',(c _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    rintro x y ⟨m,n,b⟩
    rcases (c _ _).mp b with e|⟨rfl,rfl⟩
    · rcases g x y ⟨m,n,e⟩ with r|⟨j,mj,z,mz,d,m',t'⟩
      · exact .inl r
      exact .inr ⟨j,mj,z,mz,d,(c _ _).mpr (.inl m'),t'⟩
    exact .inr ⟨_,NatPlus.mem H i,_,NatPlus.mem H u,(N.succ_spec _ _).mpr rfl,
      (c _ _).mpr (.inl l),t⟩

include N in
theorem total (r : NatPlus.Rule) (rd : Reads r (part V) (wObj H) O)
    (base : ∀ a : Num V, ∃ y : Num V, ∀ z : Num V, O.start (ι a) (ι z) ↔ ι y = ι z)
    (next : ∀ a u : Num V, ∃ y : Num V, ∀ z : Num V, O.next (ι a) (ι u) (ι z) ↔ ι y = ι z)
    (a i : Num V) : ∃ y, ∀ z, Computed H O a i z ↔ y = z := by
  let P := fun i => ∃ y, ∀ z, Computed H O a i z ↔ y = z
  apply induction H N _ (functional_matrix r) (prepare H a) P (functional_real H O r rd a)
  · obtain ⟨y,b⟩ := base a
    exact ⟨y,fun z => (computed_zero H N O a z).trans ((b z).trans (old_inj H).eq_iff)⟩
  · intro j prior
    obtain ⟨u,b⟩ := prior
    obtain ⟨y,c⟩ := next a u
    refine ⟨y,fun z => (computed_step H N O a j z).trans ?_⟩
    simp only [b,exists_eq_left']
    exact (c z).trans (old_inj H).eq_iff

include N in
theorem plus_total (a i : Num V) :
    ∃ y, ∀ z, Computed H (Plus (part V)) a i z ↔ y = z := by
  apply total H N _ plusRule (plus_reads _ _)
  · exact fun a => ⟨a,fun _ => Iff.rfl⟩
  · intro _ u
    exact ⟨N.S u,fun z => (N.succ_spec u z).trans (eq_comm.trans (old_inj H).eq_iff.symm)⟩

noncomputable def plus (a i : Num V) : Num V := (plus_total H N a i).choose

theorem plus_spec (a i v : Num V) :
    Computed H (Plus (part V)) a i v ↔ plus H N a i = v :=
  (plus_total H N a i).choose_spec v

include N in
theorem times_total (a i : Num V) :
    ∃ y, ∀ z, Computed H (Times (part V) (wObj H)) a i z ↔ y = z := by
  apply total H N _ mulRule (mul_reads _ _)
  · intro _
    exact ⟨N.zero,fun z => (N.zero_spec z).trans (eq_comm.trans (old_inj H).eq_iff.symm)⟩
  · intro b u
    exact ⟨plus H N u b,fun z => (plus_spec H N u b z).trans (old_inj H).eq_iff.symm⟩

noncomputable def times (a i : Num V) : Num V := (times_total H N a i).choose

theorem times_spec (a i v : Num V) :
    Computed H (Times (part V) (wObj H)) a i v ↔ times H N a i = v :=
  (times_total H N a i).choose_spec v

theorem add_zero (x : Num V) : plus H N x N.zero = x :=
  (plus_spec H N _ _ _).mp ((computed_zero H N _ _ _).mpr rfl)

theorem add_step (x y : Num V) : plus H N x (N.S y) = N.S (plus H N x y) := by
  refine (plus_spec H N _ _ _).mp ((computed_step H N _ _ _ _).mpr ?_)
  exact ⟨_,(plus_spec H N x y _).mpr rfl,(N.succ_spec _ _).mpr rfl⟩

theorem mul_zero (x : Num V) : times H N x N.zero = N.zero := by
  exact (times_spec H N _ _ _).mp
    ((computed_zero H N _ _ _).mpr ((N.zero_spec _).mpr rfl))

theorem mul_step (x y : Num V) :
    times H N x (N.S y) = plus H N (times H N x y) x := by
  refine (times_spec H N _ _ _).mp ((computed_step H N _ _ _ _).mpr ?_)
  exact ⟨_,(times_spec H N x y _).mpr rfl,(plus_spec H N _ _ _).mpr rfl⟩

structure Arithmetic (H : HeadData V) (N : Naturals H) where
  plus : Num V → Num V → Num V
  times : Num V → Num V → Num V
  add_zero : ∀ x, plus x N.zero = x
  add_step : ∀ x y, plus x (N.S y) = N.S (plus x y)
  mul_zero : ∀ x, times x N.zero = N.zero
  mul_step : ∀ x y, times x (N.S y) = plus (times x y) x
  addDef : PairGraph.Defines H plus
  mulDef : PairGraph.Defines H times
  plus_spec : ∀ a i v, Computed H (Plus (part V)) a i v ↔ plus a i = v
  times_spec : ∀ a i v, Computed H (Times (part V) (wObj H)) a i v ↔ times a i = v

noncomputable def arithmetic : Arithmetic H N where
  plus := plus H N
  times := times H N
  add_zero := add_zero H N
  add_step := add_step H N
  mul_zero := mul_zero H N
  mul_step := mul_step H N
  addDef := defines H _ plusRule (plus_reads _ _) _ (plus_spec H N)
  mulDef := defines H _ mulRule (mul_reads _ _) _ (times_spec H N)

  plus_spec := plus_spec H N
  times_spec := times_spec H N

#print axioms numbers
#print axioms induction
#print axioms total
#print axioms arithmetic

end OmegaY.PTO.Gap.Thin.BareNumbers
