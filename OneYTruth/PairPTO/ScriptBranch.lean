import OneYTruth.PairPTO.KB
import OneYTruth.PairPTO.Scripts

/-! The tree of legal scripts presents the unmodified round relation. -/
namespace OneY.PairPTO.Scripts

def branch (s : Nat) : KB.Branching (R s) where
  next b i := (finish s i (some b)).getD b
  enabled b i := (finish s i (some b)).isSome = true
  steps := by
    intro a b
    rw [round_iff]
    apply exists_congr
    intro i
    cases finish s i (some a) <;> simp

theorem valid_iff (s : Nat) (b : State) (p : List Nat) :
    (branch s).valid b p ↔ (eval s p (some b)).isSome = true := by
  induction p generalizing b with
  | nil => exact iff_of_true trivial rfl
  | cons i p ih =>
    rw [KB.Branching.valid_cons,ih]
    change ((finish s i (some b)).isSome = true ∧
      (eval s p (some ((finish s i (some b)).getD b))).isSome = true) ↔
        (eval s p (finish s i (some b))).isSome = true
    cases finish s i (some b) <;> simp [eval_none]

end OneY.PairPTO.Scripts
