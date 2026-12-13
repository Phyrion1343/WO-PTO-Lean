import TBMS.BandsNativeSimulation

namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS

noncomputable section

private theorem entries_nonempty_between {M : HeightModel} {x : Expr} {root i last : Nat}
    (before : root < i) (after : i < last) (valid : last < x.columns.length)
    (anc : isAncestor (sourceMatrix M x) 0 root last = true) (live : 0 < (endpoints M x).card) :
    x.columns[i].entries ≠ [] := by
  have less := entry_lt_of_ancestor_of_ancestorBelow_between anc (by intro r hr; omega)
    before after (source_entry M x root 0 (before.trans (after.trans valid)) live)
    (source_entry M x i 0 (after.trans valid) live)
  intro zero
  simp [zero, profile] at less

/-- Agreement and UNIT alone supply the active masks for all copies. An
internal physical zero is ruled out by the bottom-row bad-root ancestry. -/
theorem native_masks (M : HeightModel) (adm : Admissible M) (pre : Expr) (last : Column)
    (ad : ∀ c ∈ (pre.snoc last).columns, Admitted M c.entries)
    (agreement : EntryAgreement M adm (pre.snoc last))
    (unit : ∀ k, UnitRow (sourceMatrix M (pre.snoc last)) k)
    (root : Nat) (bad : Vertical) (known : (nativeGrid M adm (pre.snoc last)).present bad)
    (below : (nativeGrid M adm (pre.snoc last)).index bad < (endpoints M (pre.snoc last)).card)
    (edge : parent ((nativeGrid M adm (pre.snoc last)).index bad) (sourceMatrix M (pre.snoc last))
      pre.columns.length = some root) (lastLive : last.entries ≠ []) :
    ∃ ts, ascensionThreshold ((pre.snoc last).columns.map columnVerticals)
      (parents (pre.snoc last).columns ((pre.snoc last).columns.map columnVerticals))
      root bad = some ts ∧ ∀ i < (pre.snoc last).columns.length,
        ∃ cut, ts[i]? = some (some cut) ∧ (nativeGrid M adm (pre.snoc last)).present cut ∧
        ∀ k, Active (sourceMatrix M (pre.snoc last)) ((nativeGrid M adm (pre.snoc last)).index bad)
          root k i ↔ k < (nativeGrid M adm (pre.snoc last)).index cut := by
  let x := pre.snoc last
  let G := nativeGrid M adm x
  let vs := x.columns.map columnVerticals
  let ps := parents x.columns vs
  have bottom := nativeGrid_bottom M adm x
  have lastIndex : pre.columns.length < x.columns.length := by simp [x, Expr.columns]
  have lastVal : x.columns[pre.columns.length] = last := by simp [x, Expr.columns]
  have anc : isAncestor (sourceMatrix M x) 0 root pre.columns.length = true := by
    have h := direct_parent_isAncestor edge
    rcases Nat.eq_zero_or_pos (G.index bad) with eq | pos
    · change isAncestor _ (G.index bad) _ _ = true at h
      simpa [eq] using h
    · exact isAncestor_of_lt_row pos h
  have cols : ∀ i, root < i → i < vs.length → ∃ finish,
      (vs[i]?.getD []).getLast? = some finish ∧
      EntryBands G (sourceMatrix M x) (G.index bad) root i finish [] (vs[i]?.getD []) (ps[i]?.getD []) := by
    intro i internal hi
    have valid : i < x.columns.length := by simpa [vs] using hi
    have prior : i ≤ pre.columns.length := by simpa [x, Expr.columns] using valid
    have nonempty : x.columns[i].entries ≠ [] := by
      rcases prior.eq_or_lt with rfl | earlier
      · simpa [lastVal] using lastLive
      · exact entries_nonempty_between internal earlier lastIndex anc (Nat.zero_lt_of_lt below)
    have someLast : (columnVerticals x.columns[i]).getLast? ≠ none := by
      intro no
      have empty := List.getLast?_eq_none_iff.mp no
      have size := congrArg List.length empty
      rw [columnVerticals_length] at size
      exact nonempty (List.length_eq_zero_iff.mp size)
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp someLast
    have vAt : vs[i]?.getD [] = columnVerticals x.columns[i] := by simp [vs, valid]
    rw [vAt]
    exact ⟨v,hv,native_entry_bands M adm x agreement unit i valid (ad _ (List.getElem_mem ..)) _ _
      below.le internal hv⟩
  obtain ⟨ts, run, _, h⟩ := ascensionThreshold_spec G (sourceMatrix M x) root bad bottom.1 bottom.2
    known vs ps cols
  exact ⟨ts,run,fun i hi => h i (by simpa [vs] using hi)⟩

end
end TBMS.Bands
