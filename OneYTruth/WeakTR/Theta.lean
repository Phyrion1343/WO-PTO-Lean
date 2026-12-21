import OneYTruth.WeakTR.Step

/-! The proposed word and its true fundamental sequence, for every finite parameter. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

def theta : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,17,10],by simp [ZeroY.Legal]⟩
def base : List ℕ := [1,3,4,2,5,8,10,4]
def packet : List ℕ := [9,14,17]

theorem theta_hit : Hit theta 0 0 8 := by
  exact ⟨rfl,rfl⟩

theorem theta_width (m : ℕ) : (expand theta m).values.length = 11 + m*3 :=
  theta_hit.width m

theorem theta_cell (m j : ℕ) (h : 8 ≤ j) (v : j < 11+m*3) :
    (expand theta m).values[j]? = packet[(j-8)%3]? := by
  have eq := theta_hit.flat m h v
  rw [eq]
  change theta.values[8 + (j-8)%3]? = _
  have := Nat.mod_lt (j-8) (show 0 < 3 by decide)
  generalize (j-8)%3 = a at *
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem theta_step (m : ℕ) :
    (expand theta m).values = base ++ (List.replicate (m+1) packet).flatten := by
  induction m with
  | zero =>
    change (expandValues theta.values theta.legal 0) = _
    rw [expandValues_zero]
    rfl
  | succ m ih =>
    have p := expandValues_nested_take theta.values theta.legal (Nat.le_succ m)
    change (expand theta (m+1)).values.take (expand theta m).values.length = (expand theta m).values at p
    rw [theta_width m] at p
    rw [List.replicate_succ',List.flatten_append,← List.append_assoc,← ih,← p]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    have suffix : (expand theta (m+1)).values.drop (11+m*3) = packet := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_drop]
      by_cases e : j < 3
      · rw [theta_cell _ _ (by omega) (by omega),show (11+m*3+j-8)%3 = j by omega]
      rw [List.getElem?_eq_none (by rw [theta_width]; omega),
        List.getElem?_eq_none (by change 3 ≤ j; omega)]
    rw [← suffix,List.take_append_drop]

end OneY.WeakTR
