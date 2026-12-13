import TBMS.NativeParents

namespace TBMS.Native

private theorem firstCrossing_defined (r : Nat) (old : List Vertical) (pos : Vertical)
    (vs : List Vertical) (as : List Addr) (hl : as.length = vs.length)
    (bound : ∀ a ∈ as, a.1 < old.length) :
    ∃ t, firstCrossing r (old.map some) pos vs as = some t := by
  induction vs generalizing pos as with
  | nil => exact ⟨_, rfl⟩
  | cons v vs ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      obtain ⟨p, j⟩ := a
      have hp := bound (p,j) (by simp)
      have lookup : (old.map some)[p]? = some (some old[p]) := by
        simp [List.getElem?_map, List.getElem?_eq_getElem hp]
      obtain ⟨t, ht⟩ := ih v as (by simpa using hl) (fun a ha => bound a (by simp [ha]))
      rw [firstCrossing]
      by_cases hr : p < r
      · exact ⟨some pos, by simp [hr]⟩
      · simp only [if_neg hr, lookup]
        by_cases hs : verticalCmp pos old[p] = .lt
        · by_cases hv : verticalCmp v old[p] = .lt
          · exact ⟨t, by simpa [hs, hv] using ht⟩
          · exact ⟨some old[p], by simp [hs, hv]⟩
        · exact ⟨some pos, by simp [hs]⟩

def ThresholdInputs (vs : List (List Vertical)) (ps : List (List Addr)) (r : Nat) : Prop :=
  ∀ i, r < i → i < vs.length →
    ∃ (v : List Vertical) (as : List Addr), vs[i]? = some v ∧ ps[i]? = some as ∧
      v ≠ [] ∧ as.length = v.length ∧ ∀ a ∈ as, a.1 < i

theorem thresholdRows_defined {vs : List (List Vertical)} {ps : List (List Addr)} {r : Nat}
    (b : Vertical) (inputs : ThresholdInputs vs ps r) (n : Nat) (hn : n ≤ vs.length) :
    ∃ old : List Vertical, thresholdRows vs ps r b n = some (old.map some) ∧ old.length = n := by
  induction n with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨old, ht, hl⟩ := ih (by omega)
    have extend (t : Vertical) (h : thresholdRow r n b (old.map some)
        (vs[n]?.getD []) (ps[n]?.getD []) = some (some t)) :
        thresholdRows vs ps r b (n+1) = some ((old ++ [t]).map some) := by
      rw [thresholdRows, ht]; simp [h]
    by_cases hr : n < r
    · exact ⟨old ++ [[]], extend [] (by simp [thresholdRow, hr]), by simp [hl]⟩
    · by_cases he : n = r
      · exact ⟨old ++ [b], extend b (by simp [thresholdRow, he]), by simp [hl]⟩
      · obtain ⟨vi, as, hv, ha, ne, hlen, bound⟩ := inputs n (by omega) (by omega)
        obtain ⟨value, hh⟩ := firstCrossing_defined r old [] vi as hlen
          (fun a h => hl ▸ bound a h)
        obtain ⟨t, hlast⟩ : ∃ t, vi.getLast? = some t := by
          cases hlast : vi.getLast? with
          | none => simp_all
          | some t => exact ⟨t, rfl⟩
        cases value with
        | none =>
          exact ⟨old ++ [t], extend t (by simp [thresholdRow, hr, he, hv, ha, hh, hlast]), by simp [hl]⟩
        | some v =>
          exact ⟨old ++ [v], extend v (by simp [thresholdRow, hr, he, hv, ha, hh]), by simp [hl]⟩

private theorem column_eq_nil_of_entries_empty {c : Column} (h : c.entries = []) : c = .nil := by
  cases c with
  | nil => rfl
  | snoc c v h' => simp [Column.entries] at h

/-- Any earlier literal zero is a barrier for the bad root. Hence all
columns strictly to the right of that root, including the terminal one,
have a defined top for the ascension-threshold fallback. -/
theorem successorData_defined (init : Expr) (last : Column) (hne : last.entries ≠ [])
    (pos : PositiveColumns (init.columns ++ [last]))
    (zero : ∃ z : Nat, init.columns[z]? = some Column.nil) :
    ∃ (data : SuccessorData) (ts : List Vertical),
      successorData init last = some data ∧ data.root < init.columns.length ∧
      data.thresholds = ts.map some ∧ ts.length = init.columns.length + 1 := by
  let n := init.columns.length
  let cols := init.columns ++ [last]
  let vs := cols.map columnVerticals
  let ps := parents cols vs
  have hlen : cols.length = n+1 := by simp [n, cols]
  have vlen : vs.length = n+1 := by simp [vs, hlen]
  have hlast : cols[n]? = some last := by simp [cols, n]
  obtain ⟨z, hz⟩ := zero
  have hzlt : z < n := (List.getElem?_eq_some_iff.mp hz).1
  have hbase : cols[z]? = some .nil := by simpa [cols, List.getElem?_append, hzlt, n] using hz
  have hn : n < cols.length := by omega
  obtain ⟨c, v, as, hc, hv, ha, vl, al, bounds⟩ := parents_window cols pos hbase n (by omega) hn
  have he : c = last := Option.some.inj (hc.symm.trans hlast)
  subst c
  let j := last.entries.length - 1
  have hindex : j < as.length := by
    have hpos := List.length_pos_iff.mpr hne
    dsimp [j]; omega
  obtain ⟨a, hj⟩ : ∃ a, as[j]? = some a := ⟨_, List.getElem?_eq_getElem hindex⟩
  obtain ⟨r, l⟩ := a
  obtain ⟨_, hr⟩ := bounds (r,l) (List.mem_of_getElem? hj)
  have hroot : r < n := hr
  have inputs : ThresholdInputs vs ps r := by
    intro i hri hiv
    obtain ⟨ci, vi, ai, hci, hvi, hai, vil, ail, bound⟩ :=
      parents_window cols pos hbase i (by omega) (by omega)
    refine ⟨vi, ai, hvi, hai, ?_, ail.trans vil.symm, fun u hu => (bound u hu).2⟩
    intro empty
    have cz : ci = .nil := column_eq_nil_of_entries_empty (List.length_eq_zero_iff.mp (by simp [empty] at vil; omega))
    subst ci
    obtain ⟨_, _, as', _, _, has', _, _, barrier⟩ := parents_window cols pos hci n (by omega) hn
    have e : as' = as := Option.some.inj (has'.symm.trans ha)
    subst as'
    have hz' := (barrier (r,l) (List.mem_of_getElem? hj)).1
    omega
  obtain ⟨ts, hts, tslen⟩ := thresholdRows_defined (before v j) inputs _ (Nat.le_refl _)
  have hthr : ascensionThreshold vs ps r (before v j) = some (ts.map some) := hts
  have hrget : r < cols.length := by omega
  change ps[n]? = some as at ha
  change vs[n]? = some v at hv
  let data : SuccessorData := ⟨r, columnSub last cols[r], ts.map some⟩
  refine ⟨data, ts, ?_, hroot, rfl, tslen.trans vlen⟩
  change (do
    let (r, _) ← (← ps[n]?)[j]?
    let b := before (← vs[n]?) j
    let off := columnSub last (← cols[r]?)
    let thresholds ← ascensionThreshold vs ps r b
    pure (SuccessorData.mk r off thresholds)) = some data
  simp [ha, hj, hv, List.getElem?_eq_getElem hrget, hthr, data]

private theorem mapM_defined {f : α → Option β} (xs : List α)
    (defined : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys ∧ ys.length = xs.length := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := defined x (by simp)
    obtain ⟨ys, hys, hl⟩ := ih (fun x hx => defined x (by simp [hx]))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys], by simp [hl]⟩

theorem copiedBlock_defined (init : Expr) (data : SuccessorData) (w : Nat)
    (ts : List Vertical) (ht : data.thresholds = ts.map some)
    (hl : init.columns.length ≤ ts.length) :
    ∃ cs, copiedBlock init data w = some cs ∧ cs.length = init.columns.length - data.root := by
  suffices ∃ cs, copiedBlock init data w = some cs ∧ cs.length =
      (List.range (init.columns.length - data.root)).length by simpa using this
  unfold copiedBlock
  apply mapM_defined
  intro i hi
  have hlt := List.mem_range.mp hi
  have hci : data.root + i < init.columns.length := by omega
  have hti : data.root + i < ts.length := by omega
  have hget : data.thresholds[data.root+i]? = some (some ts[data.root+i]) := by
    simp [ht, List.getElem?_map, List.getElem?_eq_getElem hti]
  by_cases h : data.offset.isEmpty
  · exact ⟨init.columns[data.root+i], by simp [List.getElem?_eq_getElem hci, h]⟩
  · exact ⟨copyColumn init.columns[data.root+i] data.offset ts[data.root+i] w,
      by simp [List.getElem?_eq_getElem hci, hget, h]⟩

theorem expandSuccessor_defined (init : Expr) (last : Column) (hne : last.entries ≠ [])
    (pos : PositiveColumns (init.columns ++ [last]))
    (zero : ∃ z : Nat, init.columns[z]? = some Column.nil) (k : Nat) :
    ∃ b, expandSuccessor init last k = some b := by
  obtain ⟨data, ts, hd, _, ht, hl⟩ := successorData_defined init last hne pos zero
  suffices ∃ b, appendBlocks init data k = some b by
    simpa [expandSuccessor, hd] using this
  induction k with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨cs, hc, _⟩ := copiedBlock_defined init data (k+1) ts ht (by omega)
    exact ⟨cs.foldl Expr.snoc x, by rw [appendBlocks, hx]; simp [appendBlock, hc]⟩

end TBMS.Native
