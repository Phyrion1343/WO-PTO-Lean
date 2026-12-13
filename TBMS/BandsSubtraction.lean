import TBMS.BandsCoordinates

/-! Entry-start sampling in the original subtraction loop. -/
namespace TBMS.Bands
open TBMS.Native

abbrev entryDelta (a b : Column) (e : Entry × Nat) : Nat :=
  e.1.1 - (b.entries[indexAfter (columnVerticals b) (before (columnVerticals a) e.2)]?.map Prod.fst).getD 0

private def subtractEntries (a b : Column) (es : List (Entry × Nat)) (off : List Entry) : List Entry := Id.run do
  let mut result := off
  for (e, j) in es do
    let d := entryDelta a b (e, j)
    if d = 0 then break
    result := result ++ [(d, e.2)]
  return result

private theorem subtractEntries_eq (a b : Column) (es : List (Entry × Nat))
    (positive : ∀ e ∈ es, 0 < entryDelta a b e) (acc : List Entry) :
    subtractEntries a b es acc = acc ++ es.map (fun e => (entryDelta a b e, e.1.2)) := by
  induction es generalizing acc with
  | nil => simp [subtractEntries]
  | cons e es ih =>
    rcases e with ⟨entry, j⟩
    have nonzero := Nat.ne_of_gt (positive (entry,j) (.head _))
    have tail := ih (fun x hx => positive x (.tail (entry,j) hx))
      (acc ++ [(entryDelta a b (entry,j), entry.2)])
    simpa [subtractEntries, nonzero] using tail

private theorem subtractEntries_member (a b : Column) (xs : List (Entry × Nat))
    (acc : List Entry) {e : Entry} (he : e ∈ subtractEntries a b xs acc) :
    e ∈ acc ∨ ∃ x ∈ xs, e = (entryDelta a b x, x.1.2) ∧ 0 < e.1 := by
  induction xs generalizing acc with
  | nil => exact .inl (by simpa [subtractEntries] using he)
  | cons x xs ih =>
    rcases x with ⟨d,j⟩
    by_cases zero : entryDelta a b (d,j) = 0
    · exact .inl (by simpa [subtractEntries, zero] using he)
    · have nxt : e ∈ subtractEntries a b xs (acc ++ [(entryDelta a b (d,j), d.2)]) := by
        simpa [subtractEntries, zero] using he
      rcases ih _ nxt with prior | ⟨x,hx,eq,pos⟩
      · rcases List.mem_append.mp prior with old | last
        · exact .inl old
        · obtain rfl : e = (entryDelta a b (d,j), d.2) := by simpa using last
          exact .inr ⟨(d,j), .head _, rfl, Nat.pos_of_ne_zero zero⟩
      · exact .inr ⟨x,.tail _ hx,eq,pos⟩

/-- Every emitted entry of the original subtraction loop has positive
coefficient and a stored height from its minuend, even if the scan stops early. -/
theorem columnSub_entry (a b : Column) {e : Entry} (he : e ∈ columnSub a b) :
    0 < e.1 ∧ ∃ v, (v, e.2) ∈ a.entries := by
  have h : e ∈ subtractEntries a b a.entries.zipIdx [] := by
    simpa only [subtractEntries, entryDelta, columnSub] using he
  rcases subtractEntries_member a b _ _ h with impossible | ⟨x, hx, rfl, pos⟩
  · simp at impossible
  · exact ⟨pos, x.1.1, List.fst_mem_of_mem_zipIdx hx⟩

/-- When the last-to-root difference is positive at every stored entry
start the original early stop is never taken. All original entry heights
are then retained in their order. -/
theorem columnSub_eq_map (a b : Column)
    (positive : ∀ e ∈ a.entries.zipIdx, 0 < entryDelta a b e) :
    columnSub a b = a.entries.zipIdx.map (fun e => (entryDelta a b e, e.1.2)) := by
  have r := subtractEntries_eq a b a.entries.zipIdx positive []
  simpa only [List.nil_append, subtractEntries, entryDelta, columnSub] using r

private theorem before_canonical (M : HeightModel) (c : Column) (hc : Admitted M c.entries) :
    ∀ j, Canonical M (before (columnVerticals c) j) := by
  intro j
  cases j with
  | zero => simp [before, Canonical]
  | succ j =>
    simp only [before]
    cases he : (columnVerticals c)[j]? with
    | none => simp [Canonical]
    | some v => exact columnVerticals_canonical M c hc v (List.mem_of_getElem? he)

/-- The sampled native offset at a stored entry is exactly the subtraction
of the root profile at that native ordinal coordinate. -/
theorem entryDelta_eq (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (a b : Column) (ha : Admitted M a.entries) (hb : Admitted M b.entries)
    (e : Entry × Nat) :
    entryDelta a b e = e.1.1 - profile M b.entries (wordHeight M (before (columnVerticals a) e.2)) := by
  unfold entryDelta
  rw [lookup_profile M positive b hb _ (before_canonical M a ha e.2)]

private theorem ofEntries_entries (xs : List Entry) : (Column.ofEntries xs).entries = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simpa only [Column.ofEntries, List.foldl_append, List.foldl_cons, List.foldl_nil, Column.entries]
      using congrArg (fun ys => ys ++ [x]) ih

private theorem verticals_congr {a b : Column} (same : a.entries.map Prod.snd = b.entries.map Prod.snd) :
    columnVerticals a = columnVerticals b := by
  let push (vs : List Vertical) (h : Expr) := vs ++ [verticalAdd (vs.getLast?.getD []) [h]]
  have h := congrArg (fun es => es.foldl push []) same
  simpa only [List.foldl_map, push, columnVerticals] using h

theorem columnSub_heights (a b : Column)
    (positive : ∀ e ∈ a.entries.zipIdx, 0 < entryDelta a b e) :
    (columnSub a b).map Prod.snd = a.entries.map Prod.snd := by
  rw [columnSub_eq_map a b positive]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map Prod.snd) (List.zipIdx_map_fst 0 a.entries)

/-- At any live row where the root coefficient agrees with its value at
the beginning of the containing terminal entry, native subtraction has the
correct pointwise value. Constancy of an ancestor on a unit band is proved
in `TBMS.Bands.ancestor_value_eq_of_value_eq`. -/
theorem profile_columnSub (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (a b : Column) (ha : Admitted M a.entries) (hb : Admitted M b.entries)
    (dpos : ∀ e ∈ a.entries.zipIdx, 0 < entryDelta a b e)
    (pos : Vertical) (hp : Canonical M pos)
    (stable : ∀ j, j = indexAfter (columnVerticals a) pos → j < a.entries.length →
        profile M b.entries (wordHeight M (before (columnVerticals a) j)) =
        profile M b.entries (wordHeight M pos)) :
    profile M (columnSub a b) (wordHeight M pos) =
      profile M a.entries (wordHeight M pos) - profile M b.entries (wordHeight M pos) := by
  let off := Column.ofEntries (columnSub a b)
  have es : off.entries = columnSub a b := ofEntries_entries _
  have same : off.entries.map Prod.snd = a.entries.map Prod.snd := es ▸ columnSub_heights a b dpos
  have adm : Admitted M off.entries := by
    intro e he
    have mem : e.2 ∈ a.entries.map Prod.snd := same ▸ List.mem_map_of_mem he
    obtain ⟨x,hx,h⟩ := List.mem_map.mp mem
    exact h ▸ ha x hx
  rw [← es, ← lookup_profile M positive off adm pos hp, ← lookup_profile M positive a ha pos hp,
    verticals_congr same, es, columnSub_eq_map a b dpos, List.getElem?_map, List.getElem?_zipIdx,
    Nat.zero_add]
  generalize hj : indexAfter (columnVerticals a) pos = j
  cases h : a.entries[j]? with
  | none => simp
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    rw [entryDelta_eq M positive a b ha hb, stable j hj.symm (List.getElem?_eq_some_iff.mp h).1]

end TBMS.Bands
