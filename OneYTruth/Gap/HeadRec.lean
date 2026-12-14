import OneYTruth.Gap.Mixed

/-!
# Primitive recursion on the shared natural numbers

All induction predicates here are formulas of the pure head language.
Only the zero and successor operations and the order of the arithmetic
reduct are used. No identification of the two additions, multiplications
or pairing functions is presumed.
-/
namespace OmegaY.PTO.Gap.Thin.HeadRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function NatPlus
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OldInduction (old_inj osucc ozero)

variable {U : Type} {V : ℕ → U → U → Prop}
  (H : HeadData V) (F : Frame V (fun _ => True)) (A : Raw (Tests V))
  (h : letI := numOrder H; KeyDecode.Numbers A)

def env (σ : ℕ → Old V) :=
  update (update (update (update (fun i => (σ (i-16)).val) 13 H.carrier)
    0 (σ 0).val) 8 (σ 1).val) 1 H.omega

theorem fits (σ : ℕ → Old V) : HeadTest.Fits H σ (env H σ) := by
  constructor
  · simp [env]
  intro i
  by_cases a : i = 0
  · subst i; simp [HeadTest.slot,env]
  by_cases b : i = 1
  · subst i; simp [HeadTest.slot,env]
  simp (disch := omega) only [env,HeadTest.slot,if_neg a,if_neg b,update_of_ne,
    Nat.add_sub_cancel]

theorem collect (p : Formula) (m : Matrix false p) (σ : ℕ → Old V) (P : Num V → Prop)
    (spec : ∀ i, p.Real (part V) (fun _ => True) (update σ 0 (OldInduction.old H i))
      (fun _ _ => False) ↔ P i) : Reals V P := by
  obtain ⟨b,c⟩ := separate H _ (HeadTest.small p) (HeadTest.fresh p) (env H σ)
  rw [show env H σ 1 = H.omega by simp [env]] at c
  refine ⟨b,fun x l => (H.numbers _).mpr ((c x).mp l).1,funext fun i => propext ?_⟩
  refine (c i.val).trans ((and_iff_right ((H.numbers _).mp i.property)).trans ?_)
  exact (HeadTest.correct m ((fits H σ).step 0 (OldInduction.old H i))).trans (spec i)

include F h in
theorem induction (p : Formula) (m : Matrix false p) (σ : ℕ → Old V) (P : Num V → Prop)
    (spec : ∀ i, p.Real (part V) (fun _ => True) (update σ 0 (OldInduction.old H i))
      (fun _ _ => False) ↔ P i)
    (base : P A.zero) (step : ∀ i, P i → P (A.S i)) : ∀ i, P i := by
  letI := numOrder H
  apply F.induction P (collect H p m σ P spec)
  intro i prev
  rcases h.pred i with rfl|⟨j,rfl⟩
  · exact base
  exact step j (prev _ ((h.agree _ _).mpr (h.step j)))

local notation "ι" => OldInduction.old H

def Computed (O : Ops (Old V)) (a i v : Num V) :=
  Cert (part V) O (wObj H) (ι a) (ι i) (ι v)

variable (O : Ops (Old V))

include F h in
theorem computed_zero (a v : Num V) :
    Computed H O a A.zero v ↔ O.start (ι a) (ι v) := by
  letI := numOrder H
  constructor
  · rintro ⟨s,l,g⟩
    rcases g _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,l⟩ with t|⟨j,m,_,_,d,_⟩
    · exact t.2
    obtain ⟨u,rfl⟩ := NatPlus.numbers H j m
    exact (h.ne_zero u ((osucc H F A h.succ u _).mp d).symm).elim
  · intro b
    obtain ⟨s,c⟩ := NatPlus.singleton H.model (ι A.zero) (ι v)
    refine ⟨s,(c _ _).mpr ⟨rfl,rfl⟩,?_⟩
    rintro x y ⟨_,_,l⟩
    obtain ⟨rfl,rfl⟩ := (c x y).mp l
    exact .inl ⟨(ozero H F A h.zero _).mpr rfl,b⟩

include F h in
theorem computed_step (a i v : Num V) :
    Computed H O a (A.S i) v ↔ ∃ u, Computed H O a i u ∧ O.next (ι a) (ι u) (ι v) := by
  letI := numOrder H
  constructor
  · rintro ⟨s,l,g⟩
    rcases g _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,l⟩ with t|⟨j,m,u,n,d,e,b⟩
    · exact (h.ne_zero i ((ozero H F A h.zero _).mp t.1)).elim
    obtain ⟨j,rfl⟩ := NatPlus.numbers H j m
    obtain ⟨u,rfl⟩ := NatPlus.numbers H u n
    have eq := h.inj ((osucc H F A h.succ j _).mp d)
    subst j
    exact ⟨u,⟨s,e,g⟩,b⟩
  · rintro ⟨u,⟨s,l,g⟩,t⟩
    obtain ⟨s',c⟩ := NatPlus.extend H.model s (ι (A.S i)) (ι v)
    refine ⟨s',(c _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    rintro x y ⟨m,n,b⟩
    rcases (c _ _).mp b with e|⟨rfl,rfl⟩
    · rcases g x y ⟨m,n,e⟩ with r|⟨j,mj,z,mz,d,m',t'⟩
      · exact .inl r
      exact .inr ⟨j,mj,z,mz,d,(c _ _).mpr (.inl m'),t'⟩
    exact .inr ⟨_,NatPlus.mem H i,_,NatPlus.mem H u,(osucc H F A h.succ _ _).mpr rfl,
      (c _ _).mpr (.inl l),t⟩

def functional (r : NatPlus.Rule) : Formula :=
  bounded 1 3 (.all 2 (.imp (bel 2 3) (iffF (cert r 3 4 0 2) (.eq 1 2))))

theorem functional_matrix (r : NatPlus.Rule) : Matrix false (functional r) :=
  .bd _ _ (by decide) (Val.all_matrix _ (Val.imp_matrix (.mem _ _)
    (Val.iff_matrix (cert_matrix _ _ _ _ _) (.eq _ _))))

def prepare (a : Num V) := update (fun _ : ℕ => wObj H) 4 (ι a)

theorem functional_real (r : NatPlus.Rule) (rd : Reads r (part V) (wObj H) O) (a i : Num V) :
    (functional r).Real (part V) (fun _ => True) (update (prepare H a) 0 (ι i))
      (fun _ _ => False) ↔ ∃ y, ∀ z, Computed H O a i z ↔ y = z := by
  unfold functional
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [prepare,wObj])]
  refine exists_congr fun y => ?_
  simp (disch := decide) only [real_all,real_imp,real_iffF,bel,Real,update_self,
    update_of_ne,prepare]
  have rel (t : Old V) := cert_real (V := part V) (D := fun _ => True) (ζ := fun _ _ => False)
    (r := r) (σ := update (update (update (prepare H a) 0 (ι i)) 1 (PairGraph.oldNum H y)) 2 t)
    O 3 4 0 2 (by simp [prepare]; exact rd)
  simp (disch := decide) only [prepare,update_self,update_of_ne] at rel
  simp_rw [rel]
  constructor
  · exact fun l z => (l _ (NatPlus.mem H z)).trans (old_inj H).eq_iff
  · intro l t ht
    obtain ⟨z,rfl⟩ := NatPlus.numbers H t ht
    exact (l z).trans (old_inj H).eq_iff.symm

include F h in
theorem total (r : NatPlus.Rule) (rd : Reads r (part V) (wObj H) O)
    (base : ∀ a : Num V, ∃ y : Num V, ∀ z : Num V, O.start (ι a) (ι z) ↔ ι y = ι z)
    (next : ∀ a u : Num V, ∃ y : Num V, ∀ z : Num V, O.next (ι a) (ι u) (ι z) ↔ ι y = ι z)
    (a i : Num V) : ∃ y, ∀ z, Computed H O a i z ↔ y = z := by
  let P := fun i => ∃ y, ∀ z, Computed H O a i z ↔ y = z
  apply induction H F A h _ (functional_matrix r) (prepare H a) P (functional_real H O r rd a)
  · obtain ⟨y,b⟩ := base a
    exact ⟨y,fun z => (computed_zero H F A h O a z).trans ((b z).trans (old_inj H).eq_iff)⟩
  · intro j prior
    obtain ⟨u,b⟩ := prior
    obtain ⟨y,c⟩ := next a u
    refine ⟨y,fun z => (computed_step H F A h O a j z).trans ?_⟩
    simp only [b,exists_eq_left']
    exact (c z).trans (old_inj H).eq_iff

include F h in
theorem plus_total (a i : Num V) :
    ∃ y, ∀ z, Computed H (Plus (part V)) a i z ↔ y = z := by
  letI := numOrder H
  apply total H F A h _ plusRule (plus_reads _ _)
  · exact fun a => ⟨a,fun _ => Iff.rfl⟩
  · intro _ u
    exact ⟨A.S u,fun z => (osucc H F A h.succ u z).trans (eq_comm.trans (old_inj H).eq_iff.symm)⟩

noncomputable def plus (a i : Num V) : Num V := (plus_total H F A h a i).choose

theorem plus_spec (a i v : Num V) :
    Computed H (Plus (part V)) a i v ↔ plus H F A h a i = v :=
  (plus_total H F A h a i).choose_spec v

include F h in
theorem times_total (a i : Num V) :
    ∃ y, ∀ z, Computed H (Times (part V) (wObj H)) a i z ↔ y = z := by
  letI := numOrder H
  apply total H F A h _ mulRule (mul_reads _ _)
  · intro _
    exact ⟨A.zero,fun z => (ozero H F A h.zero z).trans (eq_comm.trans (old_inj H).eq_iff.symm)⟩
  · intro b u
    exact ⟨plus H F A h u b,fun z => (plus_spec H F A h u b z).trans (old_inj H).eq_iff.symm⟩

noncomputable def times (a i : Num V) : Num V := (times_total H F A h a i).choose

theorem times_spec (a i v : Num V) :
    Computed H (Times (part V) (wObj H)) a i v ↔ times H F A h a i = v :=
  (times_total H F A h a i).choose_spec v

theorem add_zero (x : Num V) : plus H F A h x A.zero = x :=
  (plus_spec H F A h _ _ _).mp ((computed_zero H F A h _ _ _).mpr rfl)

theorem add_step (x y : Num V) : plus H F A h x (A.S y) = A.S (plus H F A h x y) := by
  letI := numOrder H
  refine (plus_spec H F A h _ _ _).mp ((computed_step H F A h _ _ _ _).mpr ?_)
  exact ⟨_,(plus_spec H F A h x y _).mpr rfl,(osucc H F A h.succ _ _).mpr rfl⟩

theorem mul_zero (x : Num V) : times H F A h x A.zero = A.zero := by
  letI := numOrder H
  exact (times_spec H F A h _ _ _).mp
    ((computed_zero H F A h _ _ _).mpr ((ozero H F A h.zero _).mpr rfl))

theorem mul_step (x y : Num V) :
    times H F A h x (A.S y) = plus H F A h (times H F A h x y) x := by
  refine (times_spec H F A h _ _ _).mp ((computed_step H F A h _ _ _ _).mpr ?_)
  exact ⟨_,(times_spec H F A h x y _).mpr rfl,(plus_spec H F A h _ _ _).mpr rfl⟩

def defines (r : NatPlus.Rule) (rd : Reads r (part V) (wObj H) O)
    (b : Num V → Num V → Num V) (spec : ∀ a i v, Computed H O a i v ↔ b a i = v) :
    PairGraph.Defines H b where
  form := cert r
  small := cert_matrix r
  slots := cert_slots r
  spec w x y z σ a i v hw hx hy hz := by
    rw [cert_real O _ _ _ _ (by rw [show σ w = wObj H from Subtype.ext hw]; exact rd),
      show σ w = wObj H from Subtype.ext hw,show σ x = ι a from Subtype.ext hx,
      show σ y = ι i from Subtype.ext hy,show σ z = ι v from Subtype.ext hz]
    exact spec a i v

structure Arithmetic (H : HeadData V) (A : Raw (Tests V)) where
  plus : Num V → Num V → Num V
  times : Num V → Num V → Num V
  add_zero : ∀ x, plus x A.zero = x
  add_step : ∀ x y, plus x (A.S y) = A.S (plus x y)
  mul_zero : ∀ x, times x A.zero = A.zero
  mul_step : ∀ x y, times x (A.S y) = plus (times x y) x
  addDef : PairGraph.Defines H plus
  mulDef : PairGraph.Defines H times

noncomputable def arithmetic : Arithmetic H A where
  plus := plus H F A h
  times := times H F A h
  add_zero := add_zero H F A h
  add_step := add_step H F A h
  mul_zero := mul_zero H F A h
  mul_step := mul_step H F A h
  addDef := defines H _ plusRule (plus_reads _ _) _ (plus_spec H F A h)
  mulDef := defines H _ mulRule (mul_reads _ _) _ (times_spec H F A h)

#print axioms collect
#print axioms induction
#print axioms total
#print axioms arithmetic

end OmegaY.PTO.Gap.Thin.HeadRec
