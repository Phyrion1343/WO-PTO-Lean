import TBMS.BandsArithmetic

/-! The original cumulative height words and strict endpoint search. -/
namespace TBMS.Bands

open TBMS.Native

def Canonical (M : HeightModel) (v : Vertical) : Prop :=
  (∀ h ∈ v, M.admits h) ∧ v.Pairwise (fun x y => M.height y ≤ M.height x)

private theorem canonical_nil (M : HeightModel) : Canonical M [] := by simp [Canonical]

private theorem add_head_canonical (M : HeightModel) (v : Vertical) (y : Expr)
    (old : Canonical M v) (hy : M.admits y) : Canonical M (verticalAdd v [y]) := by
  induction v using List.reverseRecOn with
  | nil => simp [verticalAdd, Canonical, hy]
  | append_singleton xs x ih =>
    have hx := old.1 x (by simp)
    obtain ⟨order, _, tailOrder⟩ := List.pairwise_append.mp old.2
    have earlier : Canonical M xs := ⟨fun a ha => old.1 a (by simp [ha]), order⟩
    by_cases small : cmp x y = .lt
    · have same : verticalAdd (xs ++ [x]) [y] = verticalAdd xs [y] := by simp [verticalAdd, small]
      rw [same]
      exact ih earlier
    · have keep : verticalAdd (xs ++ [x]) [y] = (xs ++ [x]) ++ [y] := by simp [verticalAdd, small]
      rw [keep]
      have le : M.height y ≤ M.height x := by
        have hc := M.comparison x y hx hy
        cases ord : cmp x y <;> simp_all [le_of_lt]
      constructor
      · intro h hh
        rcases List.mem_append.mp hh with prior | final
        · exact old.1 h prior
        · obtain rfl : h = y := by simpa using final
          exact hy
      · apply List.pairwise_append.mpr
        refine ⟨old.2, by simp, ?_⟩
        intro z hz b hb
        obtain rfl : b = y := by simpa using hb
        rcases List.mem_append.mp hz with first | endval
        · exact le.trans (tailOrder z first x (by simp))
        · obtain rfl : z = x := by simpa using endval
          exact le

private def endsFrom : List Entry → Vertical → List Vertical
  | [], _ => []
  | a :: xs, start =>
    let next := verticalAdd start [a.2]
    next :: endsFrom xs next

private theorem fold_ends (es : List Entry) (acc : List Vertical) :
    es.foldl (fun vs e => vs ++ [verticalAdd (vs.getLast?.getD []) [e.2]]) acc =
      acc ++ endsFrom es (acc.getLast?.getD []) := by
  induction es generalizing acc with
  | nil => simp [endsFrom]
  | cons a es ih => simp [endsFrom, ih]

private theorem ends_native (c : Column) : columnVerticals c = endsFrom c.entries [] := by
  simp [columnVerticals, fold_ends]

theorem columnVerticals_canonical (M : HeightModel) (c : Column) (hc : Admitted M c.entries) :
    ∀ v ∈ columnVerticals c, Canonical M v := by
  rw [ends_native]
  suffices general : ∀ (es : List Entry) (v : Vertical), Admitted M es → Canonical M v →
      ∀ k ∈ endsFrom es v, Canonical M k from general c.entries [] hc (canonical_nil M)
  intro es
  induction es with
  | nil => simp [endsFrom]
  | cons a es ih =>
    intro v h hv k hk
    have ok := add_head_canonical M v a.2 hv (h a (.head _))
    rcases List.mem_cons.mp hk with rfl | rest
    · exact ok
    · exact ih _ (fun b hb => h b (.tail a hb)) ok k rest

/-- Ordinal coordinate at a physical entry index. -/
def entryStart (M : HeightModel) (es : List Entry) (j : Nat) : Ordinal :=
  wordHeight M ((es.take j).map Prod.snd)

private theorem ends_get (M : HeightModel) (es : List Entry) (w : Vertical)
    (hw : Canonical M w) (ad : Admitted M es) (j : Nat) (hj : j < es.length) :
    ∃ top, (endsFrom es w)[j]? = some top ∧
      wordHeight M top = wordHeight M w + entryStart M es (j+1) := by
  induction es generalizing j w with
  | nil => contradiction
  | cons a es ih =>
    have ha := ad a (.head _)
    let next := verticalAdd w [a.2]
    have hn := add_head_canonical M w a.2 hw ha
    have val : wordHeight M next = wordHeight M w + M.height a.2 := by
      rw [wordHeight_verticalAdd M _ _ hw.1 (by simpa using ha)]
      simp [wordHeight]
    cases j with
    | zero => exact ⟨next,rfl,by simpa [entryStart, wordHeight] using val⟩
    | succ j =>
      obtain ⟨t, ht, hv⟩ := ih next hn (fun e he => ad e (.tail a he)) j (by simpa using hj)
      exact ⟨t,ht,by simpa [val, entryStart, wordHeight, add_assoc] using hv⟩

theorem columnVerticals_end (M : HeightModel) (c : Column) (ad : Admitted M c.entries)
    (j : Nat) (hj : j < c.entries.length) :
    ∃ top, (columnVerticals c)[j]? = some top ∧ wordHeight M top = entryStart M c.entries (j+1) := by
  simpa [ends_native, wordHeight] using ends_get M c.entries [] (canonical_nil M) ad j hj

theorem before_height (M : HeightModel) (c : Column) (ad : Admitted M c.entries)
    (j : Nat) (hj : j ≤ c.entries.length) :
    wordHeight M (before (columnVerticals c) j) = entryStart M c.entries j := by
  cases j with
  | zero => simp [before, entryStart]
  | succ j =>
    obtain ⟨v,hv,eq⟩ := columnVerticals_end M c ad j (by omega)
    simpa [before, hv] using eq

theorem entryStart_succ (M : HeightModel) (es : List Entry) (j : Nat) (hj : j < es.length) :
    entryStart M es (j+1) = entryStart M es j + M.height es[j].2 := by
  unfold entryStart
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, wordHeight_append]
  simp only [Option.toList_some, List.map_cons, List.map_nil, wordHeight, add_zero]

theorem profile_after_prefix (M : HeightModel) (before after : List Entry) (δ : Ordinal) :
    profile M (before ++ after) (wordHeight M (before.map Prod.snd) + δ) = profile M after δ := by
  induction before with
  | nil => simp [wordHeight]
  | cons a bs ih =>
    have le : M.height a.2 ≤ M.height a.2 + (wordHeight M (bs.map Prod.snd) + δ) := le_self_add
    change (if (M.height a.2 + wordHeight M (bs.map Prod.snd)) + δ < M.height a.2 then a.1
      else profile M (bs ++ after) ((M.height a.2 + wordHeight M (bs.map Prod.snd) + δ) - M.height a.2)) = _
    rw [add_assoc, if_neg (not_lt.mpr le), Ordinal.add_sub_cancel]
    exact ih

theorem profile_in_entry (M : HeightModel) (es : List Entry) (j : Nat) (hj : j < es.length)
    (t : Ordinal) (lo : entryStart M es j ≤ t) (hi : t < entryStart M es (j+1)) :
    profile M es t = es[j].1 := by
  rw [entryStart_succ M es j hj] at hi
  have inner := (Ordinal.sub_lt_of_le lo).mpr hi
  have split := List.take_append_drop j es
  rw [List.drop_eq_getElem_cons hj] at split
  calc
    profile M es t = profile M (es.take j ++ es[j] :: es.drop (j+1))
        (entryStart M es j + (t - entryStart M es j)) := by rw [split, Ordinal.add_sub_cancel_of_le lo]
    _ = profile M (es[j] :: es.drop (j+1)) (t - entryStart M es j) := profile_after_prefix M _ _ _
    _ = _ := by
      change (if _ then _ else _) = _
      split
      · rfl
      · rename_i no
        exact (no inner).elim

theorem profile_past_end (M : HeightModel) (es : List Entry) (t : Ordinal)
    (lo : entryStart M es es.length ≤ t) : profile M es t = 0 := by
  have bound : wordHeight M (es.map Prod.snd) ≤ t := by simpa [entryStart] using lo
  simpa [Ordinal.add_sub_cancel_of_le bound, profile] using
    profile_after_prefix M es [] (t - wordHeight M (es.map Prod.snd))

private theorem cmp_gt_iff (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (x y : Vertical) (hx : Canonical M x) (hy : Canonical M y) :
    verticalCmp x y = .gt ↔ wordHeight M y < wordHeight M x := by
  have spec := verticalCmp_spec M positive x y hx.1 hy.1 hx.2 hy.2
  cases e : verticalCmp x y <;> simp_all [le_of_lt]

/-- Looking up the first endpoint strictly above a row agrees with the
coefficient function of the native column. At an endpoint the next entry
is used; queries at and above the whole column return its implicit zero. -/
theorem lookup_profile (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (c : Column) (hc : Admitted M c.entries) (pos : Vertical) (hp : Canonical M pos) :
    (c.entries[indexAfter (columnVerticals c) pos]?.map Prod.fst).getD 0 =
      profile M c.entries (wordHeight M pos) := by
  rw [ends_native]
  suffices general : ∀ (es : List Entry) (start : Vertical),
      Admitted M es → Canonical M start → wordHeight M start ≤ wordHeight M pos →
      (es[indexAfter (endsFrom es start) pos]?.map Prod.fst).getD 0 =
        profile M es (wordHeight M pos - wordHeight M start) by
    simpa [wordHeight] using general c.entries [] hc (canonical_nil M) (by simp [wordHeight])
  intro es
  induction es with
  | nil => simp [profile]
  | cons a es ih =>
    intro start ok hs afterStart
    let next := verticalAdd start [a.2]
    have ha := ok a (.head _)
    have hn : Canonical M next := add_head_canonical M start a.2 hs ha
    have nextHeight : wordHeight M next = wordHeight M start + M.height a.2 := by
      rw [wordHeight_verticalAdd M _ _ hs.1 (by simpa using ha)]
      simp [wordHeight]
    have gt := cmp_gt_iff M positive next pos hn hp
    rw [nextHeight] at gt
    change ((a :: es)[((next :: endsFrom es next).findIdx (fun v => verticalCmp v pos == .gt))]?.map Prod.fst).getD 0 =
      if wordHeight M pos - wordHeight M start < M.height a.2 then a.1
      else profile M es (wordHeight M pos - wordHeight M start - M.height a.2)
    by_cases inside : wordHeight M pos < wordHeight M start + M.height a.2
    · have test := gt.mpr inside
      simp [List.findIdx_cons, test, Ordinal.sub_lt_of_le afterStart, inside]
    · have test : verticalCmp next pos ≠ .gt := fun h => inside (gt.mp h)
      have tb : (verticalCmp next pos == .gt) = false := beq_eq_false_iff_ne.mpr test
      have lower : wordHeight M next ≤ wordHeight M pos := nextHeight ▸ le_of_not_gt inside
      have rest := ih next (fun b hb => ok b (.tail a hb)) hn lower
      simpa [List.findIdx_cons, tb, Ordinal.sub_lt_of_le afterStart, inside,
        Ordinal.sub_sub, nextHeight, indexAfter] using rest

end TBMS.Bands
