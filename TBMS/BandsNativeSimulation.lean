import TBMS.GridSupport
import TBMS.BandsExpansion
import TBMS.NativeParents

/-! Relate actual native entry-start addresses to the parent forest of the
matrix on the finite set of all stored ordinal endpoints. -/
namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS

noncomputable section

def sourceMatrix (M : HeightModel) (x : Expr) : BMSArray :=
  bandMatrix M (starts (endpoints M x)) x.columns

def EntryAgreement (M : HeightModel) (adm : Admissible M) (x : Expr) : Prop :=
  ∀ i (hi : i < x.columns.length) j (hj : j < x.columns[i].entries.length),
    ∃ p a,
      ((parents x.columns (x.columns.map columnVerticals))[i]? >>= (·[j]?)) = some (p,a) ∧
      parent ((nativeGrid M adm x).index (before (columnVerticals x.columns[i]) j))
        (sourceMatrix M x) i = some p

theorem source_entry (M : HeightModel) (x : Expr) (i j : Nat) (hi : i < x.columns.length)
    (hj : j < (endpoints M x).card) :
    entry? (sourceMatrix M x) i j = some
      (profile M x.columns[i].entries ((starts (endpoints M x))[j]'(by simpa using hj))) := by
  simp [sourceMatrix, entry?, bandMatrix, sampled, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show j < (starts (endpoints M x)).length by simpa using hj)]

theorem source_value (M : HeightModel) (x : Expr) (i j : Nat) (hi : i < x.columns.length)
    (hj : j < (endpoints M x).card) :
    value (sourceMatrix M x) j i =
      profile M x.columns[i].entries ((starts (endpoints M x))[j]'(by simpa using hj)) := by
  rw [value, source_entry M x i j hi hj]
  rfl

theorem present_before (M : HeightModel) (adm : Admissible M) (x : Expr)
    {c : Column} (hc : c ∈ x.columns) (ac : Admitted M c.entries) (j : Nat) :
    (nativeGrid M adm x).present (before (columnVerticals c) j) := by
  cases j with
  | zero => exact (nativeGrid_bottom M adm x).1
  | succ j =>
    simp only [before]
    cases h : (columnVerticals c)[j]? with
    | none => exact (nativeGrid_bottom M adm x).1
    | some v => exact nativeGrid_stored M adm x hc ac (List.mem_of_getElem? h)

theorem sample_value_on_entry (M : HeightModel) (adm : Admissible M) (x : Expr)
    (i : Nat) (hi : i < x.columns.length) (ad : Admitted M x.columns[i].entries)
    (j : Nat) (hj : j < x.columns[i].entries.length) (k : Nat)
    (lo : (nativeGrid M adm x).index (before (columnVerticals x.columns[i]) j) ≤ k)
    (up : k < (nativeGrid M adm x).index (before (columnVerticals x.columns[i]) (j+1))) :
    value (sourceMatrix M x) k i = x.columns[i].entries[j].1 := by
  let c := x.columns[i]
  have kc : k < (endpoints M x).card := up.trans_le (nativeGrid_index_le M adm x _)
  have known := present_before M adm x (List.getElem_mem ..) ad
  have left := nativeGrid_start_lt M adm x _ (known j) ⟨k,kc⟩
  have right := nativeGrid_start_lt M adm x _ (known (j+1)) ⟨k,kc⟩
  have lower := le_of_not_gt (left.not.mpr (not_lt.mpr lo))
  have upper := right.mpr up
  rw [before_height M _ ad j hj.le] at lower
  rw [before_height M _ ad (j+1) hj] at upper
  rw [source_value M x i k hi kc]
  exact profile_in_entry M _ j hj _ lower upper

private theorem EntryBands.fromIndex {G : EndpointGrid} {m : BMSArray} {bad root col : Nat}
    {vs : List Vertical} {ps : List Addr} {finish : Vertical}
    (known : ∀ j, G.present (before vs j))
    (last : before vs vs.length = finish)
    (ended : ∀ k, G.index finish ≤ k → ¬ Active m bad root k col)
    (h : ∀ j (hj : j < vs.length), ∃ p a, ps[j]? = some (p,a) ∧ G.index (before vs j) < G.index vs[j] ∧
      (∀ k, G.index (before vs j) ≤ k → k < G.index vs[j] → parent k m col = some p) ∧
      ((∃ v, entry? m p (G.index vs[j]) = some v) ∨ ¬ Active m bad root (G.index vs[j]) col)) :
    EntryBands G m bad root col finish [] vs ps := by
  suffices general : ∀ j, j ≤ vs.length →
      EntryBands G m bad root col finish (before vs j) (vs.drop j) (ps.drop j) by
    simpa [before] using general 0 (Nat.zero_le _)
  exact go
where
  go (j : Nat) (le : j ≤ vs.length) :
      EntryBands G m bad root col finish (before vs j) (vs.drop j) (ps.drop j) := by
    rcases le.eq_or_lt with eq | lt
    · rw [eq, last, List.drop_length]
      exact .endBands (last ▸ known _) ended
    · obtain ⟨p,a,hp,rise,edge,bd⟩ := h j lt
      obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp hp
      have suc : before vs (j+1) = vs[j] := by simp [before, List.getElem?_eq_getElem lt]
      rw [List.drop_eq_getElem_cons lt, List.drop_eq_getElem_cons bound, eq]
      apply EntryBands.next (known j) (suc ▸ known _) rise edge bd
      exact suc ▸ go (j+1) lt
  termination_by vs.length - j

private theorem sampled_row_absent (M : HeightModel) (x : Expr) (col k : Nat)
    (outside : (endpoints M x).card ≤ k) : entry? (sourceMatrix M x) col k = none := by
  unfold sourceMatrix entry? bandMatrix
  cases h : x.columns[col]? with
  | none => simp [h]
  | some c => simp [h, sampled, List.getElem?_eq_none (by simpa using outside :
          (starts (endpoints M x)).length ≤ k)]

/-- UNIT plus agreement at each stored entry start gives exactly the
whole-entry forest information needed by the actual ascension loop. -/
theorem native_entry_bands (M : HeightModel) (adm : Admissible M) (x : Expr)
    (agreement : EntryAgreement M adm x) (unit : ∀ k, UnitRow (sourceMatrix M x) k)
    (i : Nat) (hi : i < x.columns.length) (ad : Admitted M x.columns[i].entries) (bad root : Nat)
    (badBound : bad ≤ (endpoints M x).card) (internal : root < i)
    {finish : Vertical} (last : (columnVerticals x.columns[i]).getLast? = some finish) :
    EntryBands (nativeGrid M adm x) (sourceMatrix M x) bad root i finish []
      (columnVerticals x.columns[i])
      ((parents x.columns (x.columns.map columnVerticals))[i]?.getD []) := by
  let c := x.columns[i]
  let G := nativeGrid M adm x
  have known := present_before M adm x (List.getElem_mem ..) ad
  have lastpos : before (columnVerticals c) (columnVerticals c).length = finish := by
    rw [List.getLast?_eq_getElem?] at last
    cases count : (columnVerticals c).length with
    | zero => simp_all [c]
    | succ n =>
      change ((columnVerticals c)[n]?).getD [] = _
      have := last
      change (columnVerticals c)[(columnVerticals c).length-1]? = some finish at this
      simpa [count] using congrArg (fun o => o.getD []) this
  have finKnown : G.present finish := lastpos ▸ known _
  apply EntryBands.fromIndex known lastpos
  · intro k lk live
    have kk : k < (endpoints M x).card := live.1.trans_le badBound
    have anc := live.2.resolve_left (Nat.ne_of_lt internal)
    obtain ⟨v,w,hv,hw,lt⟩ := ancestor_entries_lt anc
    have b := source_entry M x i k hi kk
    rw [b] at hw
    have startGe := le_of_not_gt ((nativeGrid_start_lt M adm x finish finKnown ⟨k,kk⟩).not.mpr (not_lt.mpr lk))
    have endVal : wordHeight M finish = entryStart M c.entries c.entries.length := by
      rw [← lastpos, columnVerticals_length, before_height M _ ad _ le_rfl]
    rw [endVal] at startGe
    have zero := profile_past_end M c.entries _ startGe
    have eq : profile M c.entries _ = w := Option.some.inj hw
    rw [zero] at eq
    omega
  · intro j hj
    have valid : j < c.entries.length := (columnVerticals_length c) ▸ hj
    obtain ⟨p,a,look,edge⟩ := agreement i hi j valid
    have simple : ((parents x.columns (x.columns.map columnVerticals))[i]?.getD [])[j]? = some (p,a) := by
      cases h : (parents x.columns (x.columns.map columnVerticals))[i]? <;> simp_all
    have suc : before (columnVerticals c) (j+1) = (columnVerticals c)[j] :=
      by rw [before, List.getElem?_eq_getElem (show j < (columnVerticals c).length from hj)]; rfl
    have he := before_height M c ad j valid.le
    have he' := before_height M c ad (j+1) valid
    have ltHeight : wordHeight M (before (columnVerticals c) j) <
        wordHeight M ((columnVerticals c)[j]) := by
      rw [← suc, he, he', entryStart_succ M _ _ valid]
      exact lt_add_of_pos_right _ (adm.positive _ (ad _ (List.getElem_mem ..)))
    have rise := (valid_boundary_lt (by simp [endpoints]) (known j).2 (suc ▸ (known (j+1)).2)).mp ltHeight
    refine ⟨p,a,simple,rise,?_,?_⟩
    · intro k lo up
      apply parent_of_constant_entry lo (unit _) (unit _) _ edge
      rw [sample_value_on_entry M adm x i hi ad j valid k lo (suc ▸ up),
        sample_value_on_entry M adm x i hi ad j valid _ le_rfl (suc ▸ rise)]
    · by_cases inner : G.index ((columnVerticals c)[j]) < (endpoints M x).card
      · exact .inl ⟨_,source_entry M x p _ ((parent_some_lt edge).trans hi) inner⟩
      · exact .inr (fun act => inner (act.1.trans_le badBound))

end
end TBMS.Bands
