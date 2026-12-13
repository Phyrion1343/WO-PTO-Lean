import TBMS.Grid

namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

noncomputable section

/-- The positive support is exactly the ordinal sum of the stored widths.
The equality also identifies the support of an implicit zero column. -/
theorem profile_pos_iff (M : HeightModel) (es : List Entry)
    (positive : ∀ e ∈ es, 0 < e.1) (t : Ordinal) :
    0 < profile M es t ↔ t < wordHeight M (es.map Prod.snd) := by
  induction es generalizing t with
  | nil => simp [profile, wordHeight]
  | cons e es ih =>
    simp only [List.map_cons, wordHeight]
    change 0 < (if t < M.height e.2 then e.1 else profile M es (t - M.height e.2)) ↔ _
    split
    · rename_i ht
      exact iff_of_true (positive e (.head _)) (ht.trans_le le_self_add)
    · rename_i ht
      rw [ih (fun k hk => positive k (.tail e hk)), Ordinal.sub_lt_of_le (le_of_not_gt ht)]

theorem physicalHeight_eq_sum (M : HeightModel) (c : Column) (ad : Admitted M c.entries) :
    physicalHeight M c = wordHeight M (c.entries.map Prod.snd) := by
  cases c with
  | nil => rfl
  | snoc p v h =>
    have prior : Admitted M p.entries := fun e he => ad e (by simp [Column.entries, he])
    have mem : M.admits h := ad (v,h) (by simp [Column.entries])
    let vs := columnVerticals p
    let last := vs.getLast?.getD []
    have ok : ∀ z ∈ last, M.admits z := by
      cases hl : vs.getLast? with
      | none => simp [last,hl]
      | some k =>
        obtain ⟨l,he⟩ := List.getLast?_eq_some_iff.mp hl
        have hk : k ∈ columnVerticals p := by change k ∈ vs; simp [he]
        simpa [last,hl] using (columnVerticals_canonical M p prior k hk).1
    have prev : wordHeight M last = physicalHeight M p := by
      unfold physicalHeight
      cases hl : vs.getLast? <;> simp_all [vs,last,wordHeight]
    have snocEq : columnVerticals (p.snoc v h) = vs ++ [verticalAdd last [h]] := by
      simp [columnVerticals,Column.entries,List.foldl_append,vs,last]
    rw [physicalHeight, snocEq]
    simp only [List.getLast?_concat,Option.map_some, Option.getD_some, Column.entries,
      List.map_append, List.map_cons, List.map_nil, wordHeight_append, wordHeight, add_zero]
    rw [wordHeight_verticalAdd M _ _ ok (by simpa using mem), prev, physicalHeight_eq_sum M p prior]
    simp [wordHeight]

theorem endpoint_le_height (M : HeightModel) (c : Column) (ad : Admitted M c.entries)
    {v : Vertical} (mem : v ∈ columnVerticals c) : wordHeight M v ≤ physicalHeight M c := by
  cases c with
  | nil => cases mem
  | snoc p val h =>
    have prior : Admitted M p.entries := fun e he => ad e (by simp [Column.entries, he])
    have eq : columnVerticals (p.snoc val h) =
        columnVerticals p ++ [verticalAdd ((columnVerticals p).getLast?.getD []) [h]] := by
      simp [columnVerticals,Column.entries,List.foldl_append]
    rw [eq] at mem
    rcases List.mem_append.mp mem with old | newest
    · have ih := endpoint_le_height M p prior old
      rw [physicalHeight_eq_sum M _ ad, Column.entries, List.map_append, wordHeight_append]
      exact ih.trans ((physicalHeight_eq_sum M p prior) ▸ le_self_add)
    · obtain rfl := List.mem_singleton.mp newest
      simp [physicalHeight,eq]

private theorem normalized_same_of_last_live (raw : BMSArray) {n : Nat}
    (unif : UniformHeight (n+1) raw) (witness : ∃ c ∈ raw, ∃ v, c[n]? = some v ∧ 0 < v) :
    trimZeroRows raw = raw := by
  obtain ⟨c,hc,v,entry,pos⟩ := witness
  have top := row_lt_supportHeight_of_getElem?_eq_some c n v entry pos.ne'
  have eq : trimHeight raw = n+1 := Nat.le_antisymm (trimHeight_le_of_uniform unif)
    (top.trans_le (supportHeight_le_trimHeight_of_mem hc))
  unfold trimZeroRows
  conv_rhs => rw [← List.map_id raw]
  apply List.map_congr_left
  intro col hm
  simp [eq,← unif col hm]

/-- Sampling on the actual endpoints has no redundant top row. Thus no
physical parent or endpoint index shifts when we build the BMS ValidArray. -/
theorem normalized_raw (M : HeightModel) (x : Expr)
    (ad : ∀ c ∈ x.columns, Admitted M c.entries)
    (pos : ∀ c ∈ x.columns, ∀ e ∈ c.entries, 0 < e.1) :
    (normalized M (endpoints M x) x).raw = bandMatrix M (starts (endpoints M x)) x.columns := by
  let s := endpoints M x
  let raw := bandMatrix M (starts s) x.columns
  change trimZeroRows raw = raw
  have unif : UniformHeight s.card raw := by
    intro col hcol
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hcol
    simp [sampled]
  cases count : s.card with
  | zero =>
    unfold trimZeroRows
    conv_rhs => rw [← List.map_id raw]
    apply List.map_congr_left
    intro col hm
    have length := (unif col hm).trans count
    simp [List.length_eq_zero_iff.mp length]
  | succ n =>
    let j : Fin s.card := ⟨n, by omega⟩
    have h0 : 0 ∉ s := by simp [s,endpoints]
    obtain ⟨_,c,hc,v,hv,eq⟩ := mem_endpoints.mp (upper_mem s j)
    let t := (starts s)[n]'(by simp [count])
    have ht : t < physicalHeight M c :=
      (start_lt_upper s h0 j).trans_le (eq ▸ endpoint_le_height M c (ad c hc) hv)
    rw [physicalHeight_eq_sum M c (ad c hc)] at ht
    apply normalized_same_of_last_live raw (count ▸ unif)
    refine ⟨sampled M (starts s) c, List.mem_map_of_mem hc,
      profile M c.entries t, ?_, (profile_pos_iff M _ (pos c hc) _).mpr ht⟩
    simp [sampled, t, count]

end
end TBMS.Geometry
