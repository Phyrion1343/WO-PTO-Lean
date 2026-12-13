import OmegaY.Geometry.VerticalEdgeKeys
import OmegaY.Rows.Lift

/-! A local version of the native VerticalRoots argument. An interval
whose jump is at most D+1 admits strict comparison using roots D,...,0.
No support bound on the rest of the frame is needed. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

private theorem same_column_lt {F : Frame} (hF : F.Ordered) {u v : F.Node}
    (hc : u.1 = v.1) (hi : u.2.val < v.2.val) : F.height u < F.height v := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨d, j⟩
  dsimp only at hc hi
  subst d
  exact hF.rows_strict c hi

private theorem same_column_le {F : Frame} (hF : F.Ordered) {u v : F.Node}
    (hc : u.1 = v.1) (hi : u.2.val ≤ v.2.val) : F.height u ≤ F.height v := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨d, j⟩
  dsimp only at hc hi
  subst d
  exact (hF.rows_strict c).monotone hi

private theorem same_column_index_eq {F : Frame} {u v : F.Node}
    (hc : u.1 = v.1) (hi : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨d, j⟩
  dsimp only at hc hi
  subst d
  obtain rfl := Fin.ext hi
  rfl

private theorem upper_of_next_index {F : Frame} {u v : F.Node}
    (hc : u.1 = v.1) (hi : v.2.val = u.2.val + 1) : F.upper u = some v := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨d, j⟩
  dsimp only at hc hi
  subst d
  have he : j = ⟨i.val + 1, by omega⟩ := Fin.ext hi
  simp only [upper, dif_pos (show i.val + 1 < F.length c by omega), he]

private theorem jump_pos_of_lt {a b : Row} (h : a < b) : 0 < Row.jump a b := by
  by_contra hn
  have he : Row.jump a b = 0 := by omega
  exact (ne_of_lt h) (Row.jump_eq_zero.mp he)

private theorem vertical_prefix_le {F : Frame} (hF : F.Ordered) {D : Nat}
    {u v : F.Node} (hHeight : F.height u < F.height v)
    (h : RootVertical hF D u v) (k : Nat) :
    rootPrefix hF D k u ≤ rootPrefix hF D k v :=
  rootPrefix_le_coarser hF (Nat.zero_le k)
    (h 0 (jump_pos_of_lt hHeight)).le

/-- The adjacent case only uses strong vertical comparisons in strictly
earlier columns. The main theorem below supplies this premise by induction. -/
private theorem adjacent {F : Frame} (hF : F.Normal)
    {D : Nat}
    {u v : F.Node} (hReal : Real u) (hUpper : F.upper u = some v)
    (hBand : Row.jump (F.height u) (F.height v) ≤ D + 1)
    (hLeft : ∀ a b : F.Node, a.1.val < u.1.val → Real a → a.1 = b.1 →
      a.2.val < b.2.val → Row.jump (F.height a) (F.height b) ≤ D + 1 →
      RootVertical hF.toOrdered D a b) :
    RootVertical hF.toOrdered D u v := by
  obtain ⟨p, hP, hRow, _, hStored⟩ := hF.upper_step u v hReal hUpper
  have hRaw : F.rawParent u = some p := (hF.rawParent_eq_P hReal).trans hP
  let d := Row.jump (F.height u) (F.height p)
  have hRow' : F.height v = Row.bump (F.height u) d := hRow
  have hPReal := real_of_value_pos hF.toOrdered (P_value hF.toOrdered hP).1
  have hPColumn := P_column_lt hF.toOrdered hP
  have hPHeight := P_height_le hF.toOrdered hP
  have hVReal : Real v := by
    have hv := (upper_spec hUpper).2
    unfold Real at *
    omega
  have hVDegree : d ≤ D := by
    rw [hRow', Row.jump_bump] at hBand
    omega
  obtain ⟨q, hQ⟩ := Q_exists_of_left hF.toOrdered ⟨ref p, hStored⟩
  obtain ⟨left, hLeftStored, _, _, hQColumn, hQIndex, hQHeight, _⟩ := Q_spec hF.toOrdered hQ
  have hLeftEq : left = p := by
    apply Option.some.inj
    rw [← F.lookup_ref left, ← F.lookup_ref p]
    exact congrArg F.lookup (Option.some.inj (hLeftStored.symm.trans hStored))
  subst left
  have hPQHeight := same_column_le hF.toOrdered hQColumn.symm hQIndex
  have hPV : Row.jump (F.height p) (F.height v) = d + 1 := by
    rw [hRow', Row.bump_eq_of_jump_le (show Row.jump (F.height u) (F.height p) ≤ d from le_rfl)]
    exact Row.jump_bump _ _
  have pqBand : Row.jump (F.height p) (F.height q) ≤ D + 1 :=
    (Row.jump_le_between hPQHeight hQHeight (show Row.jump (F.height p) (F.height v) ≤ D + 1 by omega)).1
  have hPQ : rootPrefix hF.toOrdered D d p ≤ rootPrefix hF.toOrdered D d q := by
    by_cases he : p.2.val = q.2.val
    · obtain rfl := same_column_index_eq hQColumn.symm he
      exact le_rfl
    · have hi : p.2.val < q.2.val := by omega
      exact vertical_prefix_le hF.toOrdered
        (same_column_lt hF.toOrdered hQColumn.symm hi)
        (hLeft p q hPColumn hPReal hQColumn.symm hi pqBand) d
  have hQV := hF.rootPrefix_candidate_le hVReal hQ D d
  have hUP := rootPrefix_eq_of_raw hF.toOrdered hRaw (D := D) (Nat.le_refl d)
  have hStrict : rootPrefix hF.toOrdered D d p < rootPrefix hF.toOrdered D d v := by
    rcases lt_or_eq_of_le hPQ with hLess | hEqual
    · exact lt_of_lt_of_le hLess hQV
    · have hOutside : d < Row.jump (F.height v) (F.height q) := by
        by_contra hn
        have hInside : Row.jump (F.height q) (F.height v) ≤ d := by
          simpa only [Row.jump_comm] using le_of_not_gt hn
        have hMax := Row.jump_max hPQHeight hQHeight
        have hJump : d < Row.jump (F.height p) (F.height q) := by omega
        have hIndex : p.2.val < q.2.val := by
          by_contra hn
          have he : p = q := same_column_index_eq hQColumn.symm (by omega)
          subst q
          simp only [Row.jump_self] at hJump
          omega
        have hContrad := hLeft p q hPColumn hPReal hQColumn.symm hIndex pqBand d hJump
        exact (ne_of_lt hContrad) hEqual
      have hSelf := hF.scaleRoot_self_of_candidate_outside hVReal hQ hOutside
      apply lt_of_le_of_ne (hPQ.trans hQV)
      intro he
      have heAt := congrArg (fun a : Row => Row.coeff a d) he
      simp only [coeff_rootPrefix, le_refl, hVDegree, and_self, if_true] at heAt
      rw [hSelf] at heAt
      have hRootBound := scaleRoot_column_le hF.toOrdered d p
      have hVColumn := (upper_spec hUpper).1
      have hVCol : v.1.val = u.1.val := congrArg Fin.val hVColumn
      omega
  intro k hk
  have hJumpUV : Row.jump (F.height u) (F.height v) = d + 1 := by
    rw [hRow', Row.jump_bump]
  have hkD : k ≤ d := by omega
  apply rootPrefix_strict_finer hF.toOrdered hkD
  rw [hUP]
  exact hStrict

/-- Vertical comparison uses only the jump across the two given nodes. -/
theorem vertical {F : Frame} (hF : F.Normal) {D : Nat}
    {u v : F.Node} (hReal : Real u) (hColumn : u.1 = v.1)
    (hIndex : u.2.val < v.2.val)
    (hBand : Row.jump (F.height u) (F.height v) ≤ D + 1) : RootVertical hF.toOrdered D u v := by
  by_cases hAdjacent : v.2.val = u.2.val + 1
  · apply adjacent hF hReal (upper_of_next_index hColumn hAdjacent) hBand
    intro a b hLeft hAReal hABColumn hABIndex hABBand
    exact vertical hF hAReal hABColumn hABIndex hABBand
  · let w : F.Node := ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩
    have hUWColumn : u.1 = w.1 := hColumn
    have hWVColumn : w.1 = v.1 := rfl
    have hUWIndex : u.2.val < w.2.val := by dsimp only [w]; omega
    have hWVIndex : w.2.val < v.2.val := by dsimp only [w]; omega
    have hWReal : Real w := by unfold Real at *; omega
    have hUWHeight := same_column_lt hF.toOrdered hUWColumn hUWIndex
    have hWVHeight := same_column_lt hF.toOrdered hWVColumn hWVIndex
    have hJump := Row.jump_max hUWHeight.le hWVHeight.le
    obtain ⟨l,r⟩ := Row.jump_le_between hUWHeight.le hWVHeight.le hBand
    have hUW := vertical hF hReal hUWColumn hUWIndex l
    have hWV := vertical hF hWReal hWVColumn hWVIndex r
    intro k hk
    have hEither : k < Row.jump (F.height u) (F.height w) ∨
        k < Row.jump (F.height w) (F.height v) := by omega
    rcases hEither with hFirst | hSecond
    · exact lt_of_lt_of_le (hUW k hFirst)
        (vertical_prefix_le hF.toOrdered hWVHeight hWV k)
    · exact lt_of_le_of_lt (vertical_prefix_le hF.toOrdered hUWHeight hUW k)
        (hWV k hSecond)
termination_by (u.1.val, v.2.val - u.2.val)
decreasing_by
  all_goals omega


end OmegaY.PTO
#print axioms OmegaY.PTO.vertical
