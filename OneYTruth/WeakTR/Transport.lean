import OneYTruth.WeakTR.Step

/-! Transport of actual numerical layers across a finite cut. The root is included. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

variable {s : ZeroY.Expr} {K d y b m c : ℕ}

abbrev cut (h : Hit s K d y) := (badAtTerminalContext (word s) h).coordinates

def column (h : Hit s K d y) (b : ℕ) : ℕ → ℕ := (cut h).parentCopy b

theorem column_lt (h : Hit s K d y) (a : b ≤ m) (u : c < s.values.length-1) :
    column h b c < s.values.length-1+m*(s.values.length-1-y) := by
  change (if c < y then c else c+b*(s.values.length-1-y)) < _
  have := Nat.mul_le_mul_right (s.values.length-1-y) a
  split <;> omega

abbrev band (s : ZeroY.Expr) (k r : ℕ) := rows (layers (word s) k).row r

theorem column_agree (h : Hit s K d y) (a : b ≤ m) (u : c < s.values.length-1)
    (j r : ℕ) :
    let x := column h b c
    let A := band (expand s m) (K+j) r
    let F := rows (layers (badAtTerminalRooted (word s) h) j).row r
    A.value x = F.value x ∧ A.forest.parent x = F.forest.parent x := by
  have g := (expandValues_layers_of_badRoot s.values s.legal m h.search (K+j)).rows r
  have e := column_lt h a u
  have t : (rows (layers (lowerTowerRooted (word s) h) (K+j)).row r) =
      rows (layers (badAtTerminalRooted (word s) h) j).row r := by
    rw [← layers_add,lowerTowerRooted_at_active]
  dsimp only
  rw [← t]
  exact ⟨g.1 _ e,g.2 _ e⟩

theorem column_rows (h : Hit s K d y) (a : b ≤ m) (u : c < s.values.length-1)
    (j r : ℕ) (hi : j = 0 → d ≤ r) :
    let x := column h b c
    let A := band (expand s m) (K+j) r
    let F := band s (K+j) r
    A.value x = F.value c ∧ A.forest.parent x = (F.forest.parent c).map (column h b) := by
  obtain ⟨v,p⟩ := column_agree h a u j r
  dsimp only at *
  rw [v,p]
  cases j with
  | zero =>
    let C := badAtTerminalContext (word s) h
    change (rows (badAtTerminalBase (word s) h) r).value _ = _ ∧
      (rows (badAtTerminalBase (word s) h) r).forest.parent _ = _
    rw [badAtTerminalBase_rows]
    constructor
    · exact (badAtTerminal_value_above (word s) h (hi rfl) _).trans
        (congrArg (band s K r).value (C.ordinaryContext.source0_parentCopy u b))
    exact (C.parent_eq_ordinary_above (hi rfl) _).trans
      (C.ordinaryContext.parent_parentCopy u b r)
  | succ j =>
    rw [badAtTerminalRooted_layers_succ,ordinaryCopy_rows_value,ordinaryCopy_rows_parent]
    let C := ordinaryCopyContext (layers (word s) (K+(j+1))).row
      (layers (word s) (K+(j+1))).positive (cut h)
    exact ⟨congrArg (band s (K+(j+1)) r).value (C.source0_parentCopy u b),
      C.parent_parentCopy u b r⟩

theorem column_height (h : Hit s K d y) (a : b ≤ m) (u : c < s.values.length-1) :
    height (layers (word (expand s m)) K).row (column h b c) =
    height (layers (word s) K).row c := by
  have e : column h b c < (expand s m).values.length := by
    rw [h.width]
    exact column_lt h a u
  refine (expandValues_height_of_badRoot s.values s.legal m h.search K e).trans ?_
  simp only [expandedMountain,lt_self_iff_false,dif_neg,not_false_eq_true,if_true]
  exact (badAtTerminalContext (word s) h).height_parentCopy u b

#print axioms column_rows

end OneY.WeakTR
