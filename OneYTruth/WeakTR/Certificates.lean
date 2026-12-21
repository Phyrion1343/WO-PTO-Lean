import OneYTruth.WeakTR.Lifts

/-! A chain of actual expansions. Each cell follows the reconstruction recurrence. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

set_option maxRecDepth 8000
set_option maxHeartbeats 550000

theorem values0 : (expand w0 2).values = [1,3,9] := by
  have c0_0 : (lowerCtx hit0 0 (by decide)).InCone 0 := LowerCopy.Context.root_inCone _
  have c0_1 : (lowerCtx hit0 0 (by decide)).InCone 1 := LowerCopy.Context.last_inCone _
  have c1_0 : (lowerCtx hit0 1 (by decide)).InCone 0 := LowerCopy.Context.root_inCone _
  have c1_1 : (lowerCtx hit0 1 (by decide)).InCone 1 := LowerCopy.Context.last_inCone _
  have e0_0_1 : cell hit0 0 0 1 = 3 := by
    exact Nat.succ.inj ((cell_seam hit0 (k:=0) (by decide)).trans (show _ = 3+1 from rfl))
  have e2_0_2 : cell hit0 2 0 2 = 1 := by
    exact (cell_final hit0 0 2 (by decide)).trans rfl
  have e1_2_2 : cell hit0 1 2 2 = 1 := by
    exact (cell_top hit0 1 2 2 (by decide) ((cone_height hit0 1 2 1 (by decide) c1_1 (by decide) (by rfl)).trans (by decide +kernel))).trans e2_0_2
  have e2_0_1 : cell hit0 2 0 1 = 1 := by
    exact Nat.succ.inj ((cell_seam hit0 (k:=2) (by decide)).trans (show _ = 1+1 from rfl))
  have e1_1_1 : cell hit0 1 1 1 = 1 := by
    exact (cell_top hit0 1 1 1 (by decide) (by decide +kernel)).trans e2_0_1
  have e1_1_2 : cell hit0 1 1 2 = 2 := by
    rw [cell_add hit0 1 1 2 1 ((cone_parent hit0 1 1 2 1 (by decide) c1_1 (by decide) (by rfl)).trans (by decide +kernel)), e1_2_2, e1_1_1]
  have e1_0_1 : cell hit0 1 0 1 = 2 := by
    exact Nat.succ.inj ((cell_seam hit0 (k:=1) (by decide)).trans (show _ = 2+1 from rfl))
  have e1_0_2 : cell hit0 1 0 2 = 4 := by
    rw [cell_add hit0 1 0 2 1 ((cone_parent hit0 1 0 2 1 (by decide) c1_1 (by decide) (by rfl)).trans (by decide +kernel)), e1_1_2, e1_0_1]
  have e0_2_2 : cell hit0 0 2 2 = 4 := by
    exact (cell_top hit0 0 2 2 (by decide) ((cone_height hit0 0 2 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_2
  have e0_1_1 : cell hit0 0 1 1 = 2 := by
    exact (cell_top hit0 0 1 1 (by decide) (by decide +kernel)).trans e1_0_1
  have e0_1_2 : cell hit0 0 1 2 = 6 := by
    rw [cell_add hit0 0 1 2 1 ((cone_parent hit0 0 1 2 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_2, e0_1_1]
  have e0_0_2 : cell hit0 0 0 2 = 9 := by
    rw [cell_add hit0 0 0 2 1 ((cone_parent hit0 0 0 2 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_2, e0_0_1]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 1
  · exact (expandValues_prefix w0.values w0.legal 2 low).trans (by
      change w0.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,9])]
      rfl)
  by_cases hi : 3 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit0.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 1 ∨ j = 2 := by omega
  rcases mid with rfl|rfl
  · exact (hit0.cell 2 (x:=1) (by decide)).trans (congrArg some ((cell_zero hit0 (Nat.zero_le _) _).trans e0_0_1))
  · exact (hit0.cell 2 (x:=2) (by decide)).trans (congrArg some ((cell_zero hit0 (Nat.zero_le _) _).trans e0_0_2))


theorem values1 : (expand w1 1).values = [1,3,4,7] := by
  have c0_0 : (lowerCtx hit1 0 (by decide)).InCone 0 := LowerCopy.Context.root_inCone _
  have c0_1 : (lowerCtx hit1 0 (by decide)).InCone 1 := cone_next c0_0 (by rfl)
  have e0_0_2 : cell hit1 0 0 2 = 4 := by
    exact Nat.succ.inj ((cell_seam hit1 (k:=0) (by decide)).trans (show _ = 4+1 from rfl))
  have e1_0_3 : cell hit1 1 0 3 = 2 := by
    exact (cell_final hit1 0 3 (by decide)).trans rfl
  have e0_2_3 : cell hit1 0 2 3 = 2 := by
    exact (cell_top hit1 0 2 3 (by decide) ((cone_height hit1 0 3 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_3
  have e1_0_2 : cell hit1 1 0 2 = 1 := by
    exact Nat.succ.inj ((cell_seam hit1 (k:=1) (by decide)).trans (show _ = 1+1 from rfl))
  have e0_1_2 : cell hit1 0 1 2 = 1 := by
    exact (cell_top hit1 0 1 2 (by decide) (by decide +kernel)).trans e1_0_2
  have e0_1_3 : cell hit1 0 1 3 = 3 := by
    rw [cell_add hit1 0 1 3 2 ((cone_parent hit1 0 1 3 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_3, e0_1_2]
  have e0_0_3 : cell hit1 0 0 3 = 7 := by
    rw [cell_add hit1 0 0 3 2 ((cone_parent hit1 0 0 3 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_3, e0_0_2]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 2
  · exact (expandValues_prefix w1.values w1.legal 1 low).trans (by
      change w1.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,4,7])]
      rfl)
  by_cases hi : 4 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit1.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 2 ∨ j = 3 := by omega
  rcases mid with rfl|rfl
  · exact (hit1.cell 1 (x:=2) (by decide)).trans (congrArg some ((cell_zero hit1 (Nat.zero_le _) _).trans e0_0_2))
  · exact (hit1.cell 1 (x:=3) (by decide)).trans (congrArg some ((cell_zero hit1 (Nat.zero_le _) _).trans e0_0_3))


theorem values2 : (expand w2 1).values = [1,3,4,2,5,9] := by
  have c0_0 : (lowerCtx hit2 0 (by decide)).InCone 0 := LowerCopy.Context.root_inCone _
  have c0_1 : (lowerCtx hit2 0 (by decide)).InCone 1 := cone_next c0_0 (by rfl)
  have c0_2 : (lowerCtx hit2 0 (by decide)).InCone 2 := cone_next c0_1 (by rfl)
  have e0_0_3 : cell hit2 0 0 3 = 2 := by
    exact Nat.succ.inj ((cell_seam hit2 (k:=0) (by decide)).trans (show _ = 2+1 from rfl))
  have e1_0_4 : cell hit2 1 0 4 = 2 := by
    exact (cell_final hit2 0 4 (by decide)).trans rfl
  have e0_2_4 : cell hit2 0 2 4 = 2 := by
    exact (cell_top hit2 0 2 4 (by decide) ((cone_height hit2 0 4 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_4
  have e1_0_3 : cell hit2 1 0 3 = 1 := by
    exact Nat.succ.inj ((cell_seam hit2 (k:=1) (by decide)).trans (show _ = 1+1 from rfl))
  have e0_1_3 : cell hit2 0 1 3 = 1 := by
    exact (cell_top hit2 0 1 3 (by decide) (by decide +kernel)).trans e1_0_3
  have e0_1_4 : cell hit2 0 1 4 = 3 := by
    rw [cell_add hit2 0 1 4 3 ((cone_parent hit2 0 1 4 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_4, e0_1_3]
  have e0_0_4 : cell hit2 0 0 4 = 5 := by
    rw [cell_add hit2 0 0 4 3 ((cone_parent hit2 0 0 4 1 (by decide) c0_1 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_4, e0_0_3]
  have e1_0_5 : cell hit2 1 0 5 = 1 := by
    exact (cell_final hit2 0 5 (by decide)).trans rfl
  have e0_2_5 : cell hit2 0 2 5 = 1 := by
    exact (cell_top hit2 0 2 5 (by decide) ((cone_height hit2 0 5 2 (by decide) c0_2 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_5
  have e0_1_5 : cell hit2 0 1 5 = 4 := by
    rw [cell_add hit2 0 1 5 4 ((cone_parent hit2 0 1 5 2 (by decide) c0_2 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_5, e0_1_4]
  have e0_0_5 : cell hit2 0 0 5 = 9 := by
    rw [cell_add hit2 0 0 5 4 ((cone_parent hit2 0 0 5 2 (by decide) c0_2 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_5, e0_0_4]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 3
  · exact (expandValues_prefix w2.values w2.legal 1 low).trans (by
      change w2.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,4,2,5,9])]
      rfl)
  by_cases hi : 6 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit2.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases mid with rfl|rfl|rfl
  · exact (hit2.cell 1 (x:=3) (by decide)).trans (congrArg some ((cell_zero hit2 (Nat.zero_le _) _).trans e0_0_3))
  · exact (hit2.cell 1 (x:=4) (by decide)).trans (congrArg some ((cell_zero hit2 (Nat.zero_le _) _).trans e0_0_4))
  · exact (hit2.cell 1 (x:=5) (by decide)).trans (congrArg some ((cell_zero hit2 (Nat.zero_le _) _).trans e0_0_5))


theorem values3 : (expand w3 2).values = [1,3,4,2,5,8,11] := by
  have e0_0_5 : cell hit3 0 0 5 = 8 := by
    exact Nat.succ.inj ((cell_seam hit3 (k:=0) (by decide)).trans (show _ = 8+1 from rfl))
  have e0_1_6 : cell hit3 0 1 6 = 3 := by
    exact (cell_final hit3 1 6 (by decide)).trans rfl
  have e0_0_6 : cell hit3 0 0 6 = 11 := by
    rw [cell_add hit3 0 0 6 5 (by decide +kernel), e0_1_6, e0_0_5]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 5
  · exact (expandValues_prefix w3.values w3.legal 2 low).trans (by
      change w3.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,4,2,5,8,11])]
      rfl)
  by_cases hi : 7 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit3.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 5 ∨ j = 6 := by omega
  rcases mid with rfl|rfl
  · exact (hit3.cell 2 (x:=5) (by decide)).trans (congrArg some ((cell_zero hit3 (Nat.zero_le _) _).trans e0_0_5))
  · exact (hit3.cell 2 (x:=6) (by decide)).trans (congrArg some ((cell_zero hit3 (Nat.zero_le _) _).trans e0_0_6))


theorem values4 : (expand w4 1).values = [1,3,4,2,5,8,10,15,20] := by
  have c0_3 : (lowerCtx hit4 0 (by decide)).InCone 3 := LowerCopy.Context.root_inCone _
  have c0_4 : (lowerCtx hit4 0 (by decide)).InCone 4 := cone_next c0_3 (by rfl)
  have c0_5 : (lowerCtx hit4 0 (by decide)).InCone 5 := cone_next c0_3 (by rfl)
  have e0_0_6 : cell hit4 0 0 6 = 10 := by
    exact Nat.succ.inj ((cell_seam hit4 (k:=0) (by decide)).trans (show _ = 10+1 from rfl))
  have e1_0_7 : cell hit4 1 0 7 = 2 := by
    exact (cell_final hit4 0 7 (by decide)).trans rfl
  have e0_3_7 : cell hit4 0 3 7 = 2 := by
    exact (cell_top hit4 0 3 7 (by decide) ((cone_height hit4 0 7 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_7
  have e1_0_6 : cell hit4 1 0 6 = 1 := by
    exact Nat.succ.inj ((cell_seam hit4 (k:=1) (by decide)).trans (show _ = 1+1 from rfl))
  have e0_2_6 : cell hit4 0 2 6 = 1 := by
    exact (cell_top hit4 0 2 6 (by decide) (by decide +kernel)).trans e1_0_6
  have e0_2_7 : cell hit4 0 2 7 = 3 := by
    rw [cell_add hit4 0 2 7 6 ((cone_parent hit4 0 2 7 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel)), e0_3_7, e0_2_6]
  have e1_0_3 : cell hit4 1 0 3 = 1 := by
    exact (cell_old hit4 (k:=1) (x:=3) (by decide) (by decide)).trans rfl
  have e0_1_3 : cell hit4 0 1 3 = 1 := by
    exact (cell_top hit4 0 1 3 (by decide) (by decide +kernel)).trans e1_0_3
  have e0_1_6 : cell hit4 0 1 6 = 2 := by
    rw [cell_add hit4 0 1 6 3 (by decide +kernel), e0_2_6, e0_1_3]
  have e0_1_7 : cell hit4 0 1 7 = 5 := by
    rw [cell_add hit4 0 1 7 6 ((cone_parent hit4 0 1 7 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_7, e0_1_6]
  have e0_0_7 : cell hit4 0 0 7 = 15 := by
    rw [cell_add hit4 0 0 7 6 ((cone_parent hit4 0 0 7 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_7, e0_0_6]
  have e1_0_8 : cell hit4 1 0 8 = 2 := by
    exact (cell_final hit4 0 8 (by decide)).trans rfl
  have e0_3_8 : cell hit4 0 3 8 = 2 := by
    exact (cell_top hit4 0 3 8 (by decide) ((cone_height hit4 0 8 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_8
  have e0_2_8 : cell hit4 0 2 8 = 3 := by
    rw [cell_add hit4 0 2 8 6 ((cone_parent hit4 0 2 8 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel)), e0_3_8, e0_2_6]
  have e0_1_8 : cell hit4 0 1 8 = 5 := by
    rw [cell_add hit4 0 1 8 6 ((cone_parent hit4 0 1 8 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_8, e0_1_6]
  have e0_0_8 : cell hit4 0 0 8 = 20 := by
    rw [cell_add hit4 0 0 8 7 ((cone_parent hit4 0 0 8 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_8, e0_0_7]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 6
  · exact (expandValues_prefix w4.values w4.legal 1 low).trans (by
      change w4.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,4,2,5,8,10,15,20])]
      rfl)
  by_cases hi : 9 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit4.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases mid with rfl|rfl|rfl
  · exact (hit4.cell 1 (x:=6) (by decide)).trans (congrArg some ((cell_zero hit4 (Nat.zero_le _) _).trans e0_0_6))
  · exact (hit4.cell 1 (x:=7) (by decide)).trans (congrArg some ((cell_zero hit4 (Nat.zero_le _) _).trans e0_0_7))
  · exact (hit4.cell 1 (x:=8) (by decide)).trans (congrArg some ((cell_zero hit4 (Nat.zero_le _) _).trans e0_0_8))


theorem values5 : (expand w5 1).values = [1,3,4,2,5,8,10,4,9,14,18] := by
  have c0_3 : (lowerCtx hit5 0 (by decide)).InCone 3 := LowerCopy.Context.root_inCone _
  have c0_4 : (lowerCtx hit5 0 (by decide)).InCone 4 := cone_next c0_3 (by rfl)
  have c0_5 : (lowerCtx hit5 0 (by decide)).InCone 5 := cone_next c0_3 (by rfl)
  have c0_6 : (lowerCtx hit5 0 (by decide)).InCone 6 := cone_next c0_3 (by rfl)
  have e0_0_7 : cell hit5 0 0 7 = 4 := by
    exact Nat.succ.inj ((cell_seam hit5 (k:=0) (by decide)).trans (show _ = 4+1 from rfl))
  have e1_0_8 : cell hit5 1 0 8 = 2 := by
    exact (cell_final hit5 0 8 (by decide)).trans rfl
  have e0_3_8 : cell hit5 0 3 8 = 2 := by
    exact (cell_top hit5 0 3 8 (by decide) ((cone_height hit5 0 8 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_8
  have e1_0_7 : cell hit5 1 0 7 = 1 := by
    exact Nat.succ.inj ((cell_seam hit5 (k:=1) (by decide)).trans (show _ = 1+1 from rfl))
  have e0_2_7 : cell hit5 0 2 7 = 1 := by
    exact (cell_top hit5 0 2 7 (by decide) (by decide +kernel)).trans e1_0_7
  have e0_2_8 : cell hit5 0 2 8 = 3 := by
    rw [cell_add hit5 0 2 8 7 ((cone_parent hit5 0 2 8 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel)), e0_3_8, e0_2_7]
  have e1_0_3 : cell hit5 1 0 3 = 1 := by
    exact (cell_old hit5 (k:=1) (x:=3) (by decide) (by decide)).trans rfl
  have e0_1_3 : cell hit5 0 1 3 = 1 := by
    exact (cell_top hit5 0 1 3 (by decide) (by decide +kernel)).trans e1_0_3
  have e0_1_7 : cell hit5 0 1 7 = 2 := by
    rw [cell_add hit5 0 1 7 3 (by decide +kernel), e0_2_7, e0_1_3]
  have e0_1_8 : cell hit5 0 1 8 = 5 := by
    rw [cell_add hit5 0 1 8 7 ((cone_parent hit5 0 1 8 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_8, e0_1_7]
  have e0_0_8 : cell hit5 0 0 8 = 9 := by
    rw [cell_add hit5 0 0 8 7 ((cone_parent hit5 0 0 8 4 (by decide) c0_4 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_8, e0_0_7]
  have e1_0_9 : cell hit5 1 0 9 = 2 := by
    exact (cell_final hit5 0 9 (by decide)).trans rfl
  have e0_3_9 : cell hit5 0 3 9 = 2 := by
    exact (cell_top hit5 0 3 9 (by decide) ((cone_height hit5 0 9 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_9
  have e0_2_9 : cell hit5 0 2 9 = 3 := by
    rw [cell_add hit5 0 2 9 7 ((cone_parent hit5 0 2 9 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel)), e0_3_9, e0_2_7]
  have e0_1_9 : cell hit5 0 1 9 = 5 := by
    rw [cell_add hit5 0 1 9 7 ((cone_parent hit5 0 1 9 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_9, e0_1_7]
  have e0_0_9 : cell hit5 0 0 9 = 14 := by
    rw [cell_add hit5 0 0 9 8 ((cone_parent hit5 0 0 9 5 (by decide) c0_5 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_9, e0_0_8]
  have e1_0_10 : cell hit5 1 0 10 = 1 := by
    exact (cell_final hit5 0 10 (by decide)).trans rfl
  have e0_3_10 : cell hit5 0 3 10 = 1 := by
    exact (cell_top hit5 0 3 10 (by decide) ((cone_height hit5 0 10 6 (by decide) c0_6 (by decide) (by rfl)).trans (by decide +kernel))).trans e1_0_10
  have e0_2_10 : cell hit5 0 2 10 = 2 := by
    rw [cell_add hit5 0 2 10 7 ((cone_parent hit5 0 2 10 6 (by decide) c0_6 (by decide) (by rfl)).trans (by decide +kernel)), e0_3_10, e0_2_7]
  have e0_1_10 : cell hit5 0 1 10 = 4 := by
    rw [cell_add hit5 0 1 10 7 ((cone_parent hit5 0 1 10 6 (by decide) c0_6 (by decide) (by rfl)).trans (by decide +kernel)), e0_2_10, e0_1_7]
  have e0_0_10 : cell hit5 0 0 10 = 18 := by
    rw [cell_add hit5 0 0 10 9 ((cone_parent hit5 0 0 10 6 (by decide) c0_6 (by decide) (by rfl)).trans (by decide +kernel)), e0_1_10, e0_0_9]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 7
  · exact (expandValues_prefix w5.values w5.legal 1 low).trans (by
      change w5.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,4,2,5,8,10,4,9,14,18])]
      rfl)
  by_cases hi : 11 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit5.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases mid with rfl|rfl|rfl|rfl
  · exact (hit5.cell 1 (x:=7) (by decide)).trans (congrArg some ((cell_zero hit5 (Nat.zero_le _) _).trans e0_0_7))
  · exact (hit5.cell 1 (x:=8) (by decide)).trans (congrArg some ((cell_zero hit5 (Nat.zero_le _) _).trans e0_0_8))
  · exact (hit5.cell 1 (x:=9) (by decide)).trans (congrArg some ((cell_zero hit5 (Nat.zero_le _) _).trans e0_0_9))
  · exact (hit5.cell 1 (x:=10) (by decide)).trans (congrArg some ((cell_zero hit5 (Nat.zero_le _) _).trans e0_0_10))


theorem values6 : (expand w6 1).values = [1,3,4,2,5,8,10,4,9,14,17,23,29] := by
  have e0_0_10 : cell hit6 0 0 10 = 17 := by
    exact Nat.succ.inj ((cell_seam hit6 (k:=0) (by decide)).trans (show _ = 17+1 from rfl))
  have e0_2_11 : cell hit6 0 2 11 = 3 := by
    exact (cell_final hit6 2 11 (by decide)).trans rfl
  have e0_2_10 : cell hit6 0 2 10 = 1 := by
    exact (cell_final hit6 2 10 (by decide)).trans rfl
  have e0_1_7 : cell hit6 0 1 7 = 2 := by
    exact (cell_original hit6 1 7 (by decide)).trans rfl
  have e0_1_10 : cell hit6 0 1 10 = 3 := by
    rw [cell_add hit6 0 1 10 7 (by decide +kernel), e0_2_10, e0_1_7]
  have e0_1_11 : cell hit6 0 1 11 = 6 := by
    rw [cell_add hit6 0 1 11 10 (by decide +kernel), e0_2_11, e0_1_10]
  have e0_0_11 : cell hit6 0 0 11 = 23 := by
    rw [cell_add hit6 0 0 11 10 (by decide +kernel), e0_1_11, e0_0_10]
  have e0_2_12 : cell hit6 0 2 12 = 3 := by
    exact (cell_final hit6 2 12 (by decide)).trans rfl
  have e0_1_12 : cell hit6 0 1 12 = 6 := by
    rw [cell_add hit6 0 1 12 10 (by decide +kernel), e0_2_12, e0_1_10]
  have e0_0_12 : cell hit6 0 0 12 = 29 := by
    rw [cell_add hit6 0 0 12 11 (by decide +kernel), e0_1_12, e0_0_11]
  apply List.ext_getElem?
  intro j
  by_cases low : j < 10
  · exact (expandValues_prefix w6.values w6.legal 1 low).trans (by
      change w6.values[j]? = _
      rw [← List.getElem?_take_of_lt low,← List.getElem?_take_of_lt low (l:=[1,3,4,2,5,8,10,4,9,14,17,23,29])]
      rfl)
  by_cases hi : 13 ≤ j
  · rw [List.getElem?_eq_none (by rw [hit6.width]; exact hi),List.getElem?_eq_none hi]
  have mid : j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases mid with rfl|rfl|rfl
  · exact (hit6.cell 1 (x:=10) (by decide)).trans (congrArg some ((cell_zero hit6 (Nat.zero_le _) _).trans e0_0_10))
  · exact (hit6.cell 1 (x:=11) (by decide)).trans (congrArg some ((cell_zero hit6 (Nat.zero_le _) _).trans e0_0_11))
  · exact (hit6.cell 1 (x:=12) (by decide)).trans (congrArg some ((cell_zero hit6 (Nat.zero_le _) _).trans e0_0_12))


end OneY.WeakTR
