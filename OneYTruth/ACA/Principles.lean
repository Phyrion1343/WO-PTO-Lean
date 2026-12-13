import OneYTruth.ACA.Quotient
import OneYTruth.ACA.CounterFormula

/-! Comparing induction in the same generic structure. For small ranked
source relations we obtain induction for every formula with parameters.
For the target relation the open predicate is progressive and proper. -/
namespace OneY.PairPTO.ACA.Generic
open Ordinal Function

variable {R : Rel} {e : Ord} {V : Voc} (g : Generic R e V)

theorem sat_counter (r x : Nat) (f : Fml) (y : Nat) (fresh : f.bound ≤ y)
    (ne : y ≠ x) (ρ : Env) :
    g.sat (Fml.counter r x f y) ρ ↔
    ∃ i, ¬g.sat f (update ρ x i) ∧ ∀ j, g.atom r j i → g.sat f (update ρ x j) := by
  let M := g.model
  have sat_update (i : Nat) :
      f.Real M.relQ M.predQ (update (M.quo ∘ ρ) x (M.quo i)) ↔
        g.sat f (update ρ x i) :=
    (M.transfer_update ρ x i f).trans (g.truth _ _).symm
  refine (g.realizes _ _).symm.trans ?_
  rw [Fml.real_counter _ _ _ _ _ _ _ fresh ne]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, rfl⟩ := M.quo_surjective a
    exact ⟨i, mt (sat_update i).mpr ha, fun j l => (sat_update j).mp (h (M.quo j) l)⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨M.quo i, mt (sat_update i).mp hi, fun b => ?_⟩
    obtain ⟨j, rfl⟩ := M.quo_surjective b
    exact fun l => (sat_update j).mpr (h j l)

theorem ti_pre_of_rank (r : Nat) (rank : Nat → Ord)
    (step : ∀ {i j}, V r i j → rank i < rank j) (low : ∀ i, rank i < e)
    (f : Fml) (ρ : Env) (x : Nat) :
    (∀ i, (∀ j, g.atom r j i → g.sat f (update ρ x j)) → g.sat f (update ρ x i)) →
      ∀ i, g.sat f (update ρ x i) := by
  intro prog i
  let y := max f.bound (x+1)
  have fresh : f.bound ≤ y := le_max_left _ _
  have ne : y ≠ x := ((Nat.lt_succ_self x).trans_le (le_max_right _ _)).ne'
  have no : ¬g.sat (Fml.counter r x f y) ρ := by
    rw [g.sat_counter r x f y fresh ne ρ]
    rintro ⟨j, hj, pred⟩
    exact hj (prog j pred)
  by_contra miss
  obtain ⟨q, _, a, b⟩ := g.both ((g.opposite _ _).mpr no) ((g.opposite _ _).mpr miss)
  obtain ⟨h, l, der⟩ := source_counter_of_rank R (V r) rank e step low f.size
  apply q.bad
  refine ⟨h, l, fun σ => ?_⟩
  let A := fun n => f.expand V (update (σ ∘ ρ) x n)
  apply (der A (fun _ => f.small _ _) (σ i)).weaken
  exact Set.insert_subset ⟨_, a, f.expand_counter V _ r x y fresh ne⟩
    (Set.singleton_subset_iff.mpr ⟨_, b, inst_subst _ _ _ _ _ _⟩)

theorem ti_pre (r : Nat) [IsWellOrder Nat (V r)] (l : type (V r) ≤ e)
    (f : Fml) (ρ : Env) (x : Nat) :
    (∀ i, (∀ j, g.atom r j i → g.sat f (update ρ x j)) → g.sat f (update ρ x i)) →
      ∀ i, g.sat f (update ρ x i) :=
  g.ti_pre_of_rank r (typein (V r)) (fun h => (typein_lt_typein _).mpr h)
    (fun i => (typein_lt_type _ i).trans_le l) f ρ x

theorem target_pre (r : Nat) (h : V r = R) :
    (∀ i, (∀ j, g.atom r j i → g.mark j) → g.mark i) ∧ ¬∀ i, g.mark i := by
  have test (i : Nat) : g.sat (.pred 0) (update id 0 i) ↔ g.mark i := by
    rw [g.truth, Fml.Pre, update_self]
  constructor
  · intro i pred
    by_contra miss
    have fresh : (Fml.pred 0).bound ≤ 1 := le_rfl
    have no : (1 : Nat) ≠ 0 := by decide
    have sat := (g.sat_counter r 0 (.pred 0) 1 fresh no id).mpr
      ⟨i, mt (test i).mp miss, fun j t => (test j).mpr (pred j t)⟩
    obtain ⟨q, _, m⟩ := sat
    apply q.bad
    have low : (10 : Ord) < epsilonAbove e := by simpa using finite_low e 10
    refine ⟨10, low, fun σ => (target_counter R).weaken (Set.singleton_subset_iff.mpr ?_)⟩
    refine ⟨_, m, ?_⟩
    simp only [dual, instances, Fml.expand_counter V _ r 0 (.pred 0) 1 fresh no,
      h, Fml.expand, update_self]
  · intro all
    obtain ⟨c, _, u, v⟩ := g.both g.start (all 0)
    exact c.no_pair ⟨1, fun _ => Small.lit⟩ u v

/-- Induction in the quotient for all definable predicates with parameters. -/
theorem ti_of_rank (r : Nat) (rank : Nat → Ord)
    (step : ∀ {i j}, V r i j → rank i < rank j) (low : ∀ i, rank i < e)
    (f : Fml) (ρ : Nat → g.model.Dom) (x : Nat) :
    (∀ i, (∀ j, g.model.relQ r j i → f.Real g.model.relQ g.model.predQ (update ρ x j)) →
      f.Real g.model.relQ g.model.predQ (update ρ x i)) →
    ∀ i, f.Real g.model.relQ g.model.predQ (update ρ x i) := by
  obtain ⟨σ, rfl⟩ := g.model.lift_assignment ρ
  have sub (i : Nat) :
      f.Real g.model.relQ g.model.predQ (update (g.model.quo ∘ σ) x (g.model.quo i)) ↔
        g.sat f (update σ x i) :=
    (g.model.transfer_update σ x i f).trans (g.truth _ _).symm
  intro prog a
  obtain ⟨i, rfl⟩ := g.model.quo_surjective a
  apply (sub i).mpr
  refine g.ti_pre_of_rank r rank step low f σ x ?_ i
  intro j h
  refine (sub j).mp (prog _ fun b l => ?_)
  obtain ⟨k, rfl⟩ := g.model.quo_surjective b
  exact (sub k).mpr (h k l)

theorem ti (r : Nat) [IsWellOrder Nat (V r)] (l : type (V r) ≤ e)
    (f : Fml) (ρ : Nat → g.model.Dom) (x : Nat) :
    (∀ i, (∀ j, g.model.relQ r j i → f.Real g.model.relQ g.model.predQ (update ρ x j)) →
      f.Real g.model.relQ g.model.predQ (update ρ x i)) →
    ∀ i, f.Real g.model.relQ g.model.predQ (update ρ x i) :=
  g.ti_of_rank r (typein (V r)) (fun h => (typein_lt_typein _).mpr h)
    (fun i => (typein_lt_type _ i).trans_le l) f ρ x

/-- The open predicate itself witnesses failure of target induction. -/
theorem target (r : Nat) (h : V r = R) :
    (∀ i, (∀ j, g.model.relQ r j i → g.model.predQ j) → g.model.predQ i) ∧
    ¬∀ i, g.model.predQ i := by
  obtain ⟨prog, proper⟩ := g.target_pre r h
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := g.model.quo_surjective a
    exact prog i (fun j l => ha (g.model.quo j) l)
  · exact fun all => proper fun i => all (g.model.quo i)

end OneY.PairPTO.ACA.Generic

#print axioms OneY.PairPTO.ACA.Generic.ti_pre
#print axioms OneY.PairPTO.ACA.Generic.target_pre
#print axioms OneY.PairPTO.ACA.Generic.ti
#print axioms OneY.PairPTO.ACA.Generic.target
