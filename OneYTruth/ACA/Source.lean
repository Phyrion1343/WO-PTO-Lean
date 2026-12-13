import OneYTruth.ACA.Structural

/-!
# Embedding the transfinite induction axiom for a source relation

Each application of the source axiom expands by its own well-founded
recursion. Its height bound depends on the supplied ordinal bound alone,
uniformly in the point, the arithmetic predicate and the target relation.
-/

namespace OneY.PairPTO.ACA
open Ordinal
open scoped Ordinal

/-- Failure of progressiveness. The first conjunct says that x fails A.
The second conjunct ranges over all predecessors of x. -/
def Form.fails (C : Nat → Nat → Prop) (A : Nat → Form) : Form :=
  .node false (fun _ => True) (fun x =>
    .node true (fun i => i ≤ 1) (fun i =>
      if i = 0 then (A x).neg else .node true (fun y => C y x) A))

private noncomputable def floorHeight (o : Ordinal.{0}) := ω ^ Order.succ o
private noncomputable def pointHeight (o : Ordinal.{0}) :=
  Order.succ (Order.succ (floorHeight o))

private theorem omega_le_floorHeight (o : Ordinal.{0}) : ω ≤ floorHeight o :=
  left_le_opow ω (lt_of_le_of_lt bot_le (Order.lt_succ o))

private theorem pointHeight_lt {a b : Ordinal.{0}} (l : a < b) :
    pointHeight a < floorHeight b := by
  have o : 1 < floorHeight b := one_lt_omega0.trans_le (omega_le_floorHeight b)
  have less : floorHeight a < floorHeight b :=
    (isNormal_opow one_lt_omega0).strictMono (Order.succ_lt_succ l)
  rw [pointHeight, Order.succ_eq_add_one, Order.succ_eq_add_one]
  exact isPrincipal_add_omega0_opow _ (isPrincipal_add_omega0_opow _ less o) o

private theorem floorHeight_lt (b : Ordinal.{0}) : floorHeight b < epsilonAbove b := by
  have low := epsilonAbove_lt b
  have one : 1 < ω ^ epsilonAbove b :=
    one_lt_opow.mpr ⟨one_lt_omega0,ne_of_gt (lt_of_le_of_lt bot_le low)⟩
  have bound : Order.succ b < epsilonAbove b := by
    rw [Order.succ_eq_add_one, ← epsilonAbove_fixed b]
    exact isPrincipal_add_omega0_opow _ (by rwa [epsilonAbove_fixed b]) one
  rw [← epsilonAbove_fixed b]
  exact (isNormal_opow one_lt_omega0).strictMono bound

private theorem source_point (R C : Nat → Nat → Prop) (rank : Nat → Ordinal.{0})
    (step : ∀ {x y}, C x y → rank x < rank y)
    {n : Nat} (A : Nat → Form) (sm : ∀ x, Small n (A x)) (x : Nat) :
    Der R 0 (pointHeight (rank x)) {Form.fails C A, A x} := by
  induction x using (InvImage.wf rank wellFounded_lt).induction with
  | h x ih =>
    let F : Nat → Form := fun i =>
      if i = 0 then (A x).neg else Form.node true (fun y => C y x) A
    let B := Form.node true (fun i => i ≤ 1) F
    let Γ : Set Form := {Form.fails C A, A x}
    have mem : Form.fails C A ∈ Γ := Set.mem_insert _ _
    refine Der.disj (i := x) (a := Order.succ (floorHeight (rank x)))
      (d := fun _ => True) (f := fun t => Form.node true (fun i => i ≤ 1)
        (fun i => if i = 0 then (A t).neg else .node true (fun y => C y t) A))
      mem trivial (Order.lt_succ _) ?_
    change Der R 0 _ (insert B Γ)
    refine Der.conj (a := fun _ => floorHeight (rank x))
      (d := fun i => i ≤ 1) (f := F) (Set.mem_insert _ _) (fun _ _ => Order.lt_succ _) ?_
    intro i _
    by_cases eq : i = 0
    · subst i
      have fin : (n : Ordinal.{0}) * 3 < ω :=
        isPrincipal_mul_omega0 (natCast_lt_omega0 n) (by
          simpa using (natCast_lt_omega0.{0} 3))
      refine ((identity R (sm x)).raise (fin.le.trans (omega_le_floorHeight _))).weaken ?_
      intro T h
      rcases Set.mem_insert_iff.mp h with rfl | eqT
      · simp [Γ]
      · rw [Set.mem_singleton_iff.mp eqT]
        simp [F]
    · simp only [F,if_neg eq]
      refine Der.conj (a := fun y => pointHeight (rank y))
        (d := fun y => C y x) (f := A) (Set.mem_insert _ _) (fun _ hy => pointHeight_lt (step hy)) ?_
      intro y hy
      refine (ih y (step hy)).weaken ?_
      intro T h
      rcases Set.mem_insert_iff.mp h with rfl | eqT
      · simp [Γ]
      · rw [Set.mem_singleton_iff.mp eqT]
        exact Set.mem_insert _ _

theorem source_ti_of_rank (R C : Nat → Nat → Prop) (rank : Nat → Ordinal.{0})
    (bound : Ordinal.{0}) (step : ∀ {x y}, C x y → rank x < rank y)
    (low : ∀ x, rank x < bound) (n : Nat) :
    ∃ h < epsilonAbove bound, ∀ A : Nat → Form, (∀ x, Small n (A x)) →
      ∀ x, Der R 0 h {Form.fails C A, A x} :=
  ⟨floorHeight bound, floorHeight_lt bound, fun A sm x =>
    (source_point R C rank step A sm x).raise (pointHeight_lt (low x)).le⟩

theorem source_ti (R C : Nat → Nat → Prop) [IsWellOrder Nat C] (n : Nat) :
    ∃ h < epsilonAbove (type C), ∀ A : Nat → Form, (∀ x, Small n (A x)) →
      ∀ x, Der R 0 h {Form.fails C A, A x} :=
  source_ti_of_rank R C (typein C) (type C)
    (fun h => (typein_lt_typein C).mpr h) (typein_lt_type C) n

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.source_ti_of_rank
#print axioms OneY.PairPTO.ACA.source_ti

