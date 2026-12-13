import OneYTruth.ACA.Source

/-!
# Discharging target progressiveness

The target predicate is open, with transfinite progress along R as a
rule. The negation of its failure-of-progress formula has a finite-height
derivation in this calculus, uniformly in R.
-/
namespace OneY.PairPTO.ACA
open Ordinal

theorem Form.fails_small {C : Nat → Nat → Prop} {A : Nat → Form} {n : Nat}
    (sm : ∀ x, Small n (A x)) : Small (n+3) (Form.fails C A) := by
  refine .node fun x _ => .node fun i _ => ?_
  by_cases h : i = 0
  · simp only [h, if_true]
    exact (sm x).neg.mono (Nat.le_succ _)
  · simp only [h, if_false]
    exact .node fun y _ => sm y

private theorem lt5 : (4 : Ordinal.{0}) < 5 := by
  simpa using (Nat.cast_lt (α := Ordinal.{0})).mpr (show 4 < 5 from by decide)

private theorem lt4 : (3 : Ordinal.{0}) < 4 := by
  simpa using (Nat.cast_lt (α := Ordinal.{0})).mpr (show 3 < 4 from by decide)

private theorem lt3 : (2 : Ordinal.{0}) < 3 := by
  simpa using (Nat.cast_lt (α := Ordinal.{0})).mpr (show 2 < 3 from by decide)

private theorem lt2 : (1 : Ordinal.{0}) < 2 := one_lt_two

theorem target_progress (R : Nat → Nat → Prop) :
    Der R 0 5 {(Form.fails R (Form.lit true)).neg} := by
  let E := (Form.fails R (Form.lit true)).neg
  let L (x i : Nat) : Form :=
    (if i = 0 then (Form.lit true x).neg else
      Form.node true (fun y => R y x) (Form.lit true)).neg
  let F (x : Nat) := Form.node false (fun i => i ≤ 1) (L x)
  refine Der.conj (d := fun _ => True) (f := F) (Set.mem_singleton _)
    (fun _ _ => lt5) ?_
  intro x _
  have mem : F x ∈ ({F x,E} : Set Form) := Set.mem_insert _ _
  refine Der.disj mem (show 0 ≤ 1 by decide) lt4 ?_
  change Der R 0 3 {Form.lit true x, F x,E}
  refine Der.disj (Set.mem_insert_of_mem _ mem) (show 1 ≤ 1 by decide) lt3 ?_
  let B := Form.node false (fun y => R y x) (Form.lit false)
  let Γ : Set Form := {B,Form.lit true x,F x,E}
  change Der R 0 2 Γ
  have p : Form.lit true x ∈ Γ := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine Der.prog p (fun _ _ => lt2) ?_
  intro y hy
  have q : B ∈ insert (Form.lit true y) Γ :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine Der.disj q hy (show (0 : Ordinal.{0}) < 1 from zero_lt_one) ?_
  exact Der.ax (n := y) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)

theorem Der.close_target {R : Nat → Nat → Prop} {k : Nat} {h : Ordinal.{0}} {x : Nat}
    (d : Der R k h {Form.fails R (Form.lit true), Form.lit true x}) :
    Der R (max k 4) (Order.succ (max h 5)) {Form.lit true x} := by
  have sm : Small 4 (Form.fails R (Form.lit true)) :=
    Form.fails_small (n := 1) (fun _ => .lit)
  refine Der.cut (sm.mono (le_max_right k 4))
    (Order.lt_succ_iff.mpr (le_max_left h 5)) (Order.lt_succ_iff.mpr (le_max_right h 5))
    (d.promote (le_max_left k 4)) (((target_progress R).promote (Nat.zero_le _)).weaken ?_)
  exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.target_progress
#print axioms OneY.PairPTO.ACA.Der.close_target

