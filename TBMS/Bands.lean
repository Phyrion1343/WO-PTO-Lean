import YesMetaZFC.BMS.Ancestor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Finite partitions of TBMS column profiles

Rows here are the intervals of a finite common partition. Refining a
constant interval repeats its row. The parent search is the original BMS
search on rectangular (zero-padded) band matrices.
-/

namespace TBMS.Bands

open YesMetaZFC.BMS

/-- Repeating a row preserves its parent forest. It suffices to preserve all
strict coefficient comparisons, even without the unit-depth hypothesis. -/
theorem parent_repeated {matrix : BMSArray} {row : Nat}
    (same : ∀ i j, entryLess matrix (row + 1) i j = entryLess matrix row i j)
    (target : Nat) : parent (row + 1) matrix target = parent row matrix target := by
  cases old : parent row matrix target with
  | none =>
      apply parent_eq_none_iff.mpr
      right
      intro candidate _
      simp [isAncestor_eq_false_of_parent_none old]
  | some found =>
      obtain ⟨targetValid, before, _, _⟩ := parent_eq_some_iff.mp old
      obtain ⟨x, y, hx, hy, hxy⟩ := parent_some_entry_lt old
      have less : entryLess matrix row found target = true := by simp [entryLess, hx, hy, hxy]
      apply parent_eq_some_iff.mpr
      refine ⟨targetValid, before, ?_, ?_⟩
      · simp [direct_parent_isAncestor old, same, less]
      · intro candidate _ eligible
        exact ancestor_le_parent old (Bool.and_eq_true_iff.mp eligible).1

/-- The original and refined partitions have the same width. At each
successive interval the coarse row index either stays put or advances by one. -/
theorem parent_refinement {fine coarse : BMSArray} (band : Nat → Nat)
    (width : fine.length = coarse.length) (base : band 0 = 0)
    (step : ∀ i, band (i + 1) = band i ∨ band (i + 1) = band i + 1)
    (values : ∀ t i j, entryLess fine t i j = entryLess coarse (band t) i j)
    (row : Nat) : parent row fine = parent (band row) coarse := by
  induction row with
  | zero =>
      rw [base]
      funext target
      apply parent_congr width
      intro candidate
      simpa [base] using values 0 candidate target
  | succ row ih =>
      rcases step row with stay | advance
      · rw [stay, ← ih]
        funext target
        apply parent_repeated
        intro i j
        rw [values, values, stay]
      · rw [advance]
        funext target
        simp only [parent_eq_greatestBelow?, width]
        congr 2
        funext candidate
        simp only [parentEligible_succ_eq_entryLess, isAncestor, ih]
        rw [values, advance]

theorem isAncestor_refinement {fine coarse : BMSArray} (band : Nat → Nat)
    (width : fine.length = coarse.length) (base : band 0 = 0)
    (step : ∀ i, band (i + 1) = band i ∨ band (i + 1) = band i + 1)
    (values : ∀ t i j, entryLess fine t i j = entryLess coarse (band t) i j)
    (row candidate target : Nat) :
    isAncestor fine row candidate target = isAncestor coarse (band row) candidate target := by
  unfold isAncestor
  rw [parent_refinement band width base step values]

/-- The finite set of strict ancestors includes the zero endpoint whenever
the queried cell has positive unit depth. -/
def ancestors (matrix : BMSArray) (row target : Nat) : Finset Nat :=
  (Finset.range target).filter (fun i => isAncestor matrix row i target = true)

@[simp] theorem mem_ancestors {matrix : BMSArray} {row target i : Nat} :
    i ∈ ancestors matrix row target ↔ isAncestor matrix row i target = true := by
  simp only [ancestors, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨isAncestor_lt h, h⟩⟩

theorem ancestors_of_parent {matrix : BMSArray} {row target found : Nat}
    (h : parent row matrix target = some found) :
    ancestors matrix row target = insert found (ancestors matrix row found) := by
  ext i
  simpa only [Finset.mem_insert, mem_ancestors] using
    (isAncestor_iff_of_parent_some (ancestor := i) h)

/-- Missing cells have value zero. For band matrices, implicit zeros inside
the partition are padded explicitly so they remain candidates for a parent. -/
def value (matrix : BMSArray) (row col : Nat) : Nat :=
  (entry? matrix col row).getD 0

/-- Exact unit-depth condition at one band. -/
def UnitRow (matrix : BMSArray) (row : Nat) : Prop :=
  ∀ col, value matrix row col = (parent row matrix col).elim 0
    (fun p => value matrix row p + 1)

theorem card_ancestors {matrix : BMSArray} {row : Nat} (unit : UnitRow matrix row)
    (col : Nat) : (ancestors matrix row col).card = value matrix row col := by
  induction col using Nat.strongRecOn with
  | ind col ih =>
      have h := unit col
      cases result : parent row matrix col with
      | none =>
          have empty : ancestors matrix row col = ∅ := by
            ext i
            simp [isAncestor_eq_false_of_parent_none result]
          simpa [empty, result] using h.symm
      | some p =>
          have fresh : p ∉ ancestors matrix row p := by
            intro hp
            exact (Nat.lt_irrefl p) (isAncestor_lt (mem_ancestors.mp hp))
          rw [ancestors_of_parent result, Finset.card_insert_of_notMem fresh,
            ih p (parent_some_lt result)]
          simpa [result] using h.symm

/-- Unit values cannot increase as the row index increases. -/
theorem value_antitone {matrix : BMSArray} {lower upper : Nat} (rows : lower < upper)
    (unitLo : UnitRow matrix lower) (unitHi : UnitRow matrix upper) (col : Nat) :
    value matrix upper col ≤ value matrix lower col := by
  rw [← card_ancestors unitHi, ← card_ancestors unitLo]
  exact Finset.card_le_card fun _ hi =>
    mem_ancestors.mpr (isAncestor_of_lt_row rows (mem_ancestors.mp hi))

/-- Even when other columns have a breakpoint, an unchanged unit coefficient
retains its entire chain, including the zero endpoint. -/
theorem ancestors_eq_of_value_eq {matrix : BMSArray} {lower upper col : Nat}
    (rows : lower < upper) (unitLo : UnitRow matrix lower) (unitHi : UnitRow matrix upper)
    (same : value matrix upper col = value matrix lower col) :
    ancestors matrix upper col = ancestors matrix lower col := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact mem_ancestors.mpr (isAncestor_of_lt_row rows (mem_ancestors.mp hi))
  · rw [card_ancestors unitHi, card_ancestors unitLo, same]

/-- An entry-start parent calculated from the old forest stays the direct
parent on every band crossed by that entry, even when other entries end. -/
theorem parent_of_constant_entry {matrix : BMSArray} {start row col p : Nat} (later : start ≤ row)
    (unitStart : UnitRow matrix start) (unitRow : UnitRow matrix row)
    (same : value matrix row col = value matrix start col)
    (original : parent start matrix col = some p) : parent row matrix col = some p := by
  rcases later.eq_or_lt with rfl | lt
  · exact original
  have seteq := ancestors_eq_of_value_eq lt unitStart unitRow same
  have originalMem : p ∈ ancestors matrix row col := seteq ▸ mem_ancestors.mpr (direct_parent_isAncestor original)
  cases h : parent row matrix col with
  | none =>
    have no := isAncestor_eq_false_of_parent_none (ancestor := p) h
    simp [no] at originalMem
  | some q =>
    have newMem : q ∈ ancestors matrix start col := seteq ▸ mem_ancestors.mpr (direct_parent_isAncestor h)
    have a := ancestor_le_parent original (mem_ancestors.mp newMem)
    have b := ancestor_le_parent h (mem_ancestors.mp originalMem)
    exact congrArg some (Nat.le_antisymm a b)

theorem ancestors_of_ancestor {matrix : BMSArray} {row root col : Nat}
    (h : isAncestor matrix row root col = true) :
    ancestors matrix row root = (ancestors matrix row col).filter (· < root) := by
  ext i
  simp only [Finset.mem_filter, mem_ancestors]
  exact ⟨fun hi => ⟨isAncestor_trans hi h, isAncestor_lt hi⟩,
    fun ⟨hi, before⟩ => (isAncestor_iff_of_intermediate before h).mp hi⟩

/-- Sampling the bad-root value at the start of a constant entry of the
terminal column gives its actual value on every subdivision of that entry. -/
theorem ancestor_value_eq_of_value_eq {matrix : BMSArray} {lower upper col root : Nat}
    (rows : lower < upper) (unitLo : UnitRow matrix lower) (unitHi : UnitRow matrix upper)
    (same : value matrix upper col = value matrix lower col)
    (h : isAncestor matrix upper root col = true) :
    value matrix upper root = value matrix lower root := by
  rw [← card_ancestors unitHi, ← card_ancestors unitLo, ancestors_of_ancestor h,
    ancestors_of_ancestor (isAncestor_of_lt_row rows h), ancestors_eq_of_value_eq rows unitLo unitHi same]

/-- The coefficient difference is the number of ancestors between the
target and its root, counting the root itself. -/
theorem difference_eq_segment_card {matrix : BMSArray} {row root col : Nat}
    (unit : UnitRow matrix row) (h : isAncestor matrix row root col = true) :
    value matrix row col - value matrix row root =
      ((ancestors matrix row col).filter (fun i => root ≤ i)).card := by
  have subset : ancestors matrix row root ⊆ ancestors matrix row col :=
    fun _ hi => mem_ancestors.mpr (isAncestor_trans (mem_ancestors.mp hi) h)
  rw [← card_ancestors unit, ← card_ancestors unit, ← Finset.card_sdiff_of_subset subset]
  congr 1
  rw [ancestors_of_ancestor h]
  ext i
  by_cases before : i < root
  · simp [before, Nat.not_le.mpr before]
  · simp [before, Nat.le_of_not_gt before]

/-- The offset used by native successor copying cannot grow at an internal
band boundary below its bad row. -/
theorem difference_antitone {matrix : BMSArray} {lower upper col root : Nat}
    (rows : lower < upper) (unitLo : UnitRow matrix lower) (unitHi : UnitRow matrix upper)
    (h : isAncestor matrix upper root col = true) :
    value matrix upper col - value matrix upper root ≤
      value matrix lower col - value matrix lower root := by
  rw [difference_eq_segment_card unitHi h,
    difference_eq_segment_card unitLo (isAncestor_of_lt_row rows h)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ancestor, index⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr
    ⟨mem_ancestors.mpr (isAncestor_of_lt_row rows (mem_ancestors.mp ancestor)), index⟩

/-- The active cells of a copied block are precisely the root or its
descendants, strictly below the bad row. -/
def Active (matrix : BMSArray) (bad root row col : Nat) : Prop :=
  row < bad ∧ (root = col ∨ isAncestor matrix row root col = true)

theorem active_parent_iff {matrix : BMSArray} {bad root row col p : Nat}
    (internal : root < col) (edge : parent row matrix col = some p) :
    Active matrix bad root row col ↔ Active matrix bad root row p := by
  simp [Active, Nat.ne_of_lt internal, isAncestor_iff_of_parent_some edge]

theorem active_lower {matrix : BMSArray} {bad root lo hi col : Nat}
    (lt : lo < hi) (h : Active matrix bad root hi col) : Active matrix bad root lo col :=
  ⟨lt.trans h.1, h.2.imp_right (isAncestor_of_lt_row lt)⟩

/-- At an entry boundary a higher parent could differ from the old parent.
If the cell remains active, the old immediate parent must nevertheless
remain active on the very next band. This justifies stopping at its cutoff. -/
theorem active_parent_at_boundary {matrix : BMSArray} {bad root row col p : Nat}
    (internal : root < col) (edge : parent row matrix col = some p)
    (defined : ∃ v, entry? matrix p (row+1) = some v)
    (h : Active matrix bad root (row+1) col) : Active matrix bad root (row+1) p := by
  have upper := h.2.resolve_left (Nat.ne_of_lt internal)
  have lower := isAncestor_lower upper
  have rootBefore := ancestor_le_parent edge lower
  refine ⟨h.1, ?_⟩
  rcases Nat.eq_or_lt_of_le rootBefore with eq | lt
  · exact .inl eq
  · apply Or.inr
    apply isAncestor_of_ancestorBelow_between upper _ lt (parent_some_lt edge) defined
    intro k klt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ klt) with rfl | earlier
    · exact direct_parent_isAncestor edge
    · exact isAncestor_of_lt_row earlier (direct_parent_isAncestor edge)

theorem inactive_above_parent_cut {matrix : BMSArray} {bad root row col p upper : Nat}
    (internal : root < col) (edge : parent row matrix col = some p)
    (defined : ∃ v, entry? matrix p (row+1) = some v)
    (cut : ¬ Active matrix bad root (row+1) p) (later : row < upper) :
    ¬ Active matrix bad root upper col := by
  intro active
  apply cut
  apply active_parent_at_boundary internal edge defined
  rcases Nat.eq_or_lt_of_le later with eq | lt
  · rw [show row + 1 = upper from eq]
    exact active
  · exact active_lower lt active

end TBMS.Bands
