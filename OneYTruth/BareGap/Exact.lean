import OneYTruth.BareGap.Compile
import OneYTruth.BareGap.SparseRefute
import OneYTruth.BareGap.FirstExact

/-!
# Finite bare cutoffs

The ordinal assigned to a seed is its position in the generated lexicographic
order. The terminal level is available as a set, with truth required only
strictly below it. No successor operation is applied to an order type.
-/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO

/-- Each individual WO theorem has order type strictly below the seed. -/
theorem global_strict {n : ℕ} (hn : 0 < n) {Q : Declared.Order}
    (p : proves (plus n) Q) : Q.otp < seedRank (n+1) := by
  match n with
  | 0 => omega
  | 1 => exact one_strict p
  | r+2 =>
    obtain ⟨S,d⟩ := Partial.guarded p
    exact Q.bound.trans_lt (Comp.Plane.compile (Nat.succ_pos r) S Q.full d)

theorem local_strict {n : ℕ} (hn : 0 < n) {Q : Declared.Order}
    (p : proves (minus n) Q) : Q.otp < seedRank (n+1) :=
  global_strict hn (lift_proof p)

/-- Simultaneous calibration for the local and the global theory, for
every positive external block count. -/
theorem integer_points {n : ℕ} (hn : 0 < n) :
    pto (minus n) = seedRank (n+1) ∧ pto (plus n) = seedRank (n+1) := by
  have u : pto (plus n) ≤ seedRank (n+1) := pto_le fun _ p => (global_strict hn p).le
  have l := local_lower hn
  exact ⟨le_antisymm ((sandwich n).trans u) l,le_antisymm u (l.trans (sandwich n))⟩

theorem seed_values (n : ℕ) : (seedWord (n+1)).val.values = [1,n+2] := rfl

theorem finite_sup :
    (⨆ k : ℕ, pto (minus (k+1))) = alpha ∧
    (⨆ k : ℕ, pto (plus (k+1))) = alpha := by
  have e : (⨆ k : ℕ, seedRank (k+2)) = alpha := (alpha_lub 2).csSup_eq (Set.range_nonempty _)
  constructor
  · simp only [fun k => (integer_points (Nat.succ_pos k)).1]
    exact e
  · simp only [fun k => (integer_points (Nat.succ_pos k)).2]
    exact e

#print axioms global_strict
#print axioms integer_points
#print axioms finite_sup
end OmegaY.PTO.Gap.Thin.Bare
