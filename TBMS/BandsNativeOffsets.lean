import TBMS.NativeParentIndex

namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS

noncomputable section

theorem before_mono (M : HeightModel) (adm : Admissible M) (x : Expr) {c : Column}
    (hc : c ∈ x.columns) (ad : Admitted M c.entries) {i j : Nat} (le : i ≤ j) (bound : j ≤ c.entries.length) :
    (nativeGrid M adm x).index (before (columnVerticals c) i) ≤
      (nativeGrid M adm x).index (before (columnVerticals c) j) := by
  induction j generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact le_rfl
  | succ j ih =>
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ lt) (by omega)).trans
        (grid_entry_rise M adm x c hc ad j bound).le

private theorem profile_at_word (M : HeightModel) (adm : Admissible M) (x : Expr)
    (i : Nat) (hi : i < x.columns.length) {w : Vertical}
    (known : (nativeGrid M adm x).present w)
    (inBounds : (nativeGrid M adm x).index w < (endpoints M x).card) :
    profile M x.columns[i].entries (wordHeight M w) =
      value (sourceMatrix M x) ((nativeGrid M adm x).index w) i := by
  rw [source_value M x _ _ hi inBounds, nativeGrid_start_at M adm x w known inBounds]

/-- Every entry sampled by subtraction is positive. On each active
ordinal band the original subtraction equals the terminal coefficient
minus the bad-root coefficient, including across intervening endpoints. -/
theorem native_offsets (M : HeightModel) (adm : Admissible M) (x : Expr)
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (unit : ∀ k, UnitRow (sourceMatrix M x) k)
    {n root last : Nat} (hn : n < x.columns.length) (hr : root < x.columns.length)
    (terminal : x.columns[n].entries.length = last+1)
    (edge : parent ((nativeGrid M adm x).index (before (columnVerticals x.columns[n]) last))
      (sourceMatrix M x) n = some root) :
    (∀ e ∈ x.columns[n].entries.zipIdx, 0 < entryDelta x.columns[n] x.columns[root] e) ∧
    ∀ k (hk : k < (endpoints M x).card), k < (nativeGrid M adm x).index (before (columnVerticals x.columns[n]) last) →
      profile M (columnSub x.columns[n] x.columns[root]) ((starts (endpoints M x))[k]'(by simpa using hk)) =
        profile M x.columns[n].entries ((starts (endpoints M x))[k]'(by simpa using hk)) -
        profile M x.columns[root].entries ((starts (endpoints M x))[k]'(by simpa using hk)) := by
  let c := x.columns[n]
  let b := x.columns[root]
  let G := nativeGrid M adm x
  let vs := columnVerticals c
  let stop (j : Nat) := G.index (before vs j)
  change c.entries.length = last+1 at terminal
  have ac := ad c (List.getElem_mem ..)
  have ab := ad b (List.getElem_mem ..)
  have known := present_before M adm x (List.getElem_mem ..) ac
  have rises {i : Nat} (h : i < c.entries.length) : stop i < stop (i+1) :=
    grid_entry_rise M adm x c (List.getElem_mem ..) ac i h
  have bound : stop last < (endpoints M x).card := (rises (terminal ▸ Nat.lt_succ_self last)).trans_le
    (nativeGrid_index_le M adm x _)
  have ancestor {k : Nat} (below : k ≤ stop last) : isAncestor (sourceMatrix M x) k root n = true := by
    rcases below.eq_or_lt with rfl | lt
    · exact direct_parent_isAncestor edge
    · exact isAncestor_of_lt_row lt (direct_parent_isAncestor edge)
  have positive : ∀ e ∈ c.entries.zipIdx, 0 < entryDelta c b e := by
    intro e he
    have ei : e.2 < c.entries.length := by simpa using List.snd_lt_add_of_mem_zipIdx he
    have valueEq : e.1 = c.entries[e.2] := by simpa using List.fst_eq_of_mem_zipIdx he
    have beforeBad : stop e.2 ≤ stop last := before_mono M adm x (c := c) (List.getElem_mem ..) ac
      (i := e.2) (j := last) (by omega) (terminal ▸ Nat.le_succ last)
    have lo := ancestor beforeBad
    obtain ⟨u,v,hu,hv,huv⟩ := ancestor_entries_lt lo
    have tgt := sample_value_on_entry M adm x n hn ac e.2 ei (stop e.2) le_rfl (rises ei)
    have tval : value (sourceMatrix M x) (stop e.2) n = v := by simp [value,hv]
    have rval : value (sourceMatrix M x) (stop e.2) root = u := by simp [value,hu]
    rw [entryDelta_eq M adm.positive c b ac ab e, profile_at_word M adm x root hr (known e.2)
      (beforeBad.trans_lt bound), rval, valueEq, ← tgt, tval]
    exact Nat.sub_pos_of_lt huv
  refine ⟨positive, ?_⟩
  intro k hk beforeBad
  obtain ⟨pos,hp,hkpos⟩ := nativeGrid_word_at M adm x ad ⟨k,hk⟩
  have eqPos : (starts (endpoints M x))[k]'(by simpa using hk) = wordHeight M pos := by
    simpa only [hkpos] using nativeGrid_start_at M adm x pos hp (hkpos ▸ hk)
  rw [eqPos]
  apply profile_columnSub M adm.positive c b ac ab positive pos hp.1
  intro j idx live
  have gridEq := indexAfter_grid M adm x hp vs (fun v hv => nativeGrid_stored M adm x
    (List.getElem_mem ..) ac hv)
  rw [hkpos] at gridEq
  have slotEq : gridSlot G vs k = j := gridEq.symm.trans idx.symm
  have range := gridSlot_interval G (nativeGrid_bottom M adm x).2 vs k
    (show gridSlot G vs k < vs.length from slotEq ▸ ((columnVerticals_length c) ▸ live))
  rw [slotEq] at range
  have base : stop j ≤ k := range.1
  have top : k < stop (j+1) := range.2
  have fixed : value (sourceMatrix M x) k root = value (sourceMatrix M x) (stop j) root := by
    rcases base.eq_or_lt with eq | lt
    · rw [eq]
    · apply ancestor_value_eq_of_value_eq lt (unit _) (unit _) _ (ancestor beforeBad.le)
      rw [sample_value_on_entry M adm x n hn ac j live k range.1 range.2,
        sample_value_on_entry M adm x n hn ac j live (stop j) le_rfl (rises live)]
  rw [profile_at_word M adm x root hr (known j) (base.trans_lt hk),
    profile_at_word M adm x root hr hp (hkpos ▸ hk), hkpos]
  exact fixed.symm

end
end TBMS.Bands
