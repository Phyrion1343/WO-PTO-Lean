import OneYTruth.ACA.Translate
import OneYTruth.ACA.Source

/-!
# Progressiveness with the binary relation inside the formula

The witness x fails A and there is no predecessor of x failing A. Both
existential quantifiers here range over all numbers, exactly as in the
expansion of a named first-order formula. The relation is a ground atom.
-/
namespace OneY.PairPTO.ACA
open Ordinal
open scoped Ordinal

def Form.con (p q : Form) : Form :=
  .node true (fun i => i ≤ 1) (fun i => if i = 0 then p else q)

def Form.existsN (p : Nat → Form) : Form :=
  .node false (fun _ => True) p

noncomputable def Form.counter (C : Nat → Nat → Prop) (A : Nat → Form) : Form :=
  .existsN fun x => .con (A x).neg
    (Form.existsN fun y => .con (.truth (C y x)) (A y).neg).neg

theorem Form.counter_small {C : Nat → Nat → Prop} {A : Nat → Form} {n : Nat}
    (sm : ∀ x, Small n (A x)) : Small (n+5) (Form.counter C A) := by
  refine .node fun x _ => .node fun i _ => ?_
  by_cases h : i = 0
  · simp only [if_pos h]
    exact (sm x).neg.mono (by omega)
  · simp only [if_neg h]
    refine Small.neg (.node fun y _ => .node fun j _ => ?_)
    by_cases l : j = 0
    · simp only [if_pos l]
      exact .node fun _ bad => bad.elim
    · simp only [if_neg l]
      exact (sm y).neg.mono (by omega)

private noncomputable def guardFloor (o : Ordinal.{0}) := ω ^ Order.succ o
private noncomputable def guardPoint (o : Ordinal.{0}) :=
  Order.succ (Order.succ (Order.succ (guardFloor o)))

private theorem omega_le_guardFloor (o : Ordinal.{0}) : ω ≤ guardFloor o :=
  left_le_opow ω (lt_of_le_of_lt bot_le (Order.lt_succ o))

private theorem guardPoint_lt {a b : Ordinal.{0}} (l : a < b) :
    guardPoint a < guardFloor b := by
  have o : 1 < guardFloor b := one_lt_omega0.trans_le (omega_le_guardFloor b)
  have less : guardFloor a < guardFloor b :=
    (isNormal_opow one_lt_omega0).strictMono (Order.succ_lt_succ l)
  rw [guardPoint, Order.succ_eq_add_one, Order.succ_eq_add_one, Order.succ_eq_add_one]
  exact isPrincipal_add_omega0_opow _ (isPrincipal_add_omega0_opow _
    (isPrincipal_add_omega0_opow _ less o) o) o

private theorem guardFloor_lt (b : Ordinal.{0}) : guardFloor b < epsilonAbove b := by
  have low := epsilonAbove_lt b
  have one : 1 < ω ^ epsilonAbove b :=
    one_lt_opow.mpr ⟨one_lt_omega0,ne_of_gt (lt_of_le_of_lt bot_le low)⟩
  have bound : Order.succ b < epsilonAbove b := by
    rw [Order.succ_eq_add_one, ← epsilonAbove_fixed b]
    exact isPrincipal_add_omega0_opow _ (by rwa [epsilonAbove_fixed b]) one
  rw [← epsilonAbove_fixed b]
  exact (isNormal_opow one_lt_omega0).strictMono bound

private theorem sourceCounterPoint (R C : Nat → Nat → Prop) (rank : Nat → Ordinal.{0})
    (step : ∀ {x y}, C x y → rank x < rank y)
    {n : Nat} (A : Nat → Form) (sm : ∀ x, Small n (A x)) (x : Nat) :
    Der R 0 (guardPoint (rank x)) {Form.counter C A, A x} := by
  induction x using (InvImage.wf rank wellFounded_lt).induction with
  | h x ih =>
    let T := guardFloor (rank x)
    let F := fun t y => Form.con (Form.truth (C y t)) (A y).neg
    let B := fun t => Form.con (A t).neg (Form.existsN (F t)).neg
    let Γ : Set Form := {Form.counter C A, A x}
    have mem : Form.counter C A ∈ Γ := Set.mem_insert _ _
    refine Der.disj (i := x) (a := Order.succ (Order.succ T))
      (d := fun _ => True) (f := B) mem trivial (Order.lt_succ _) ?_
    change Der R 0 _ (insert (B x) Γ)
    refine Der.conj (a := fun _ => Order.succ T) (d := fun i => i ≤ 1)
      (f := fun i => if i = 0 then (A x).neg else (Form.existsN (F x)).neg)
      (Set.mem_insert _ _) (fun _ _ => Order.lt_succ _) ?_
    intro i _
    by_cases eq : i = 0
    · subst i
      have fin : (n : Ordinal.{0}) * 3 < ω :=
        isPrincipal_mul_omega0 (natCast_lt_omega0 n) (by
          simpa using (natCast_lt_omega0.{0} 3))
      refine ((identity R (sm x)).raise
        ((fin.le.trans (omega_le_guardFloor (rank x))).trans (Order.lt_succ T).le)).weaken ?_
      intro U h
      rcases Set.mem_insert_iff.mp h with rfl | eqU
      · simp [Γ]
      · rw [Set.mem_singleton_iff.mp eqU]
        exact Set.mem_insert _ _
    · simp only [if_neg eq]
      refine Der.conj (a := fun _ => T) (d := fun _ => True) (f := fun y => (F x y).neg)
        (Set.mem_insert _ _) (fun _ _ => Order.lt_succ _) ?_
      intro y _
      let G := fun j : Nat => (if j = 0 then Form.truth (C y x) else (A y).neg).neg
      by_cases hy : C y x
      · refine Der.disj (d := fun j => j ≤ 1) (f := G)
          (Set.mem_insert _ _) (show 1 ≤ 1 by decide) (guardPoint_lt (step hy)) ?_
        have e : G 1 = A y := Form.neg_neg _
        rw [e]
        refine (ih y (step hy)).weaken ?_
        intro U u
        rcases Set.mem_insert_iff.mp u with rfl | eqU
        · simp [Γ]
        · rw [Set.mem_singleton_iff.mp eqU]
          exact Set.mem_insert _ _
      · refine Der.disj (d := fun j => j ≤ 1) (f := G)
          (Set.mem_insert _ _) (show 0 ≤ 1 by decide)
          (lt_of_lt_of_le omega0_pos (omega_le_guardFloor (rank x))) ?_
        exact (Form.not_truth_der R hy).weaken
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem source_counter_of_rank (R C : Nat → Nat → Prop) (rank : Nat → Ordinal.{0})
    (bound : Ordinal.{0}) (step : ∀ {x y}, C x y → rank x < rank y)
    (low : ∀ x, rank x < bound) (n : Nat) :
    ∃ h < epsilonAbove bound, ∀ A : Nat → Form, (∀ x, Small n (A x)) →
      ∀ x, Der R 0 h {Form.counter C A, A x} :=
  ⟨guardFloor bound, guardFloor_lt bound, fun A sm x =>
    (sourceCounterPoint R C rank step A sm x).raise (guardPoint_lt (low x)).le⟩

theorem source_counter (R C : Nat → Nat → Prop) [IsWellOrder Nat C] (n : Nat) :
    ∃ h < epsilonAbove (type C), ∀ A : Nat → Form, (∀ x, Small n (A x)) →
      ∀ x, Der R 0 h {Form.counter C A, A x} :=
  source_counter_of_rank R C (typein C) (type C)
    (fun h => (typein_lt_typein C).mpr h) (typein_lt_type C) n

private theorem beforeNext (n : Nat) : (n : Ordinal.{0}) < ((n+1 : Nat) : Ordinal.{0}) :=
  Nat.cast_lt.mpr (Nat.lt_succ_self _)

theorem target_counter (R : Nat → Nat → Prop) :
    Der R 0 10 {(Form.counter R (Form.lit true)).neg} := by
  let E := (Form.counter R (Form.lit true)).neg
  let B := fun x y => Form.con (Form.truth (R y x)) (Form.lit false y)
  let L := fun x (i : Nat) => (if i = 0 then Form.lit false x else (Form.existsN (B x)).neg).neg
  let F := fun x => Form.node false (fun i => i ≤ 1) (L x)
  have lim : ((5 : Nat) : Ordinal.{0}) < 10 := by
    simpa using (Nat.cast_lt (α := Ordinal.{0})).mpr (show 5 < 10 by decide)
  refine Der.conj (d := fun _ => True) (f := F) (Set.mem_singleton _)
    (fun _ _ => lim) ?_
  intro x _
  have mem : F x ∈ ({F x,E} : Set Form) := Set.mem_insert _ _
  refine Der.disj mem (show 0 ≤ 1 by decide) (beforeNext 4) ?_
  change Der R 0 _ {Form.lit true x,F x,E}
  refine Der.disj (Set.mem_insert_of_mem _ mem) (show 1 ≤ 1 by decide) (beforeNext 3) ?_
  have eq : L x 1 = Form.existsN (B x) := Form.neg_neg _
  rw [eq]
  let Γ : Set Form := {Form.existsN (B x),Form.lit true x,F x,E}
  change Der R 0 _ Γ
  have p : Form.lit true x ∈ Γ := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine Der.prog p (fun _ _ => beforeNext 2) ?_
  intro y hy
  have q : Form.existsN (B x) ∈ insert (Form.lit true y) Γ :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine Der.disj (d := fun _ => True) (f := B x) (i := y) q trivial (beforeNext 1) ?_
  refine Der.conj (d := fun i => i ≤ 1)
    (f := fun i => if i = 0 then Form.truth (R y x) else Form.lit false y)
    (Set.mem_insert _ _) (fun _ _ => beforeNext 0) ?_
  intro i _
  by_cases u : i = 0
  · simp only [if_pos u]
    exact (Form.truth_der R hy).weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · simp only [if_neg u]
    exact Der.ax (n := y) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))) (Set.mem_insert _ _)

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.source_counter
#print axioms OneY.PairPTO.ACA.target_counter

