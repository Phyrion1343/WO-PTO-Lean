import TBMS.BandsNativeSimulation

namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS
noncomputable section

/-- The entry of a physical column active on band k, or the column length
when the row is already above its support. -/
def gridSlot (G : EndpointGrid) (vs : List Vertical) (k : Nat) : Nat :=
  vs.findIdx (fun top => decide (k < G.index top))

private theorem findIdx_congr_mem {xs : List α} {f g : α → Bool} (he : ∀ a ∈ xs, f a = g a) :
    xs.findIdx f = xs.findIdx g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [List.findIdx_cons, he a (.head _), ih (fun b hb => he _ (.tail _ hb))]

theorem nativeGrid_gt (M : HeightModel) (adm : Admissible M) (x : Expr) {a b : Vertical}
    (ha : (nativeGrid M adm x).present a) (hb : (nativeGrid M adm x).present b) :
    verticalCmp a b = .gt ↔ (nativeGrid M adm x).index b < (nativeGrid M adm x).index a := by
  have spec := verticalCmp_spec M adm.positive a b ha.1.1 hb.1.1 ha.1.2 hb.1.2
  have grid := valid_boundary_lt (s := endpoints M x) (by simp [endpoints]) hb.2 ha.2
  change _ ↔ boundaryIndex _ _ < boundaryIndex _ _
  rw [← grid]
  clear grid
  cases h : verticalCmp a b <;> simp_all [le_of_lt]

theorem indexAfter_grid (M : HeightModel) (adm : Admissible M) (x : Expr) {pos : Vertical}
    (hp : (nativeGrid M adm x).present pos) (vs : List Vertical)
    (known : ∀ v ∈ vs, (nativeGrid M adm x).present v) :
    indexAfter vs pos = gridSlot (nativeGrid M adm x) vs ((nativeGrid M adm x).index pos) := by
  apply findIdx_congr_mem
  intro top ht
  apply Bool.eq_iff_iff.mpr
  simpa using nativeGrid_gt M adm x (known _ ht) hp

theorem verticalParent_grid (M : HeightModel) (adm : Admissible M) (x : Expr) {pos : Vertical}
    (hp : (nativeGrid M adm x).present pos) (vs : List Vertical)
    (known : ∀ v ∈ vs, (nativeGrid M adm x).present v) (as : List Addr) {k : Nat}
    (hk : (nativeGrid M adm x).index pos = k+1) :
    verticalParent pos as vs = as[gridSlot (nativeGrid M adm x) vs k]? := by
  unfold verticalParent
  congr 1
  apply findIdx_congr_mem
  intro top ht
  have lt := (nativeGrid M adm x).less top pos (known _ ht) hp
  rw [hk] at lt
  apply Bool.eq_iff_iff.mpr
  simp [lt]

theorem gridSlot_interval (G : EndpointGrid) (bottom : G.index [] = 0) (vs : List Vertical) (k : Nat)
    (hi : gridSlot G vs k < vs.length) :
    G.index (before vs (gridSlot G vs k)) ≤ k ∧ k < G.index (before vs (gridSlot G vs k+1)) := by
  let j := gridSlot G vs k
  have up : k < G.index vs[j] := of_decide_eq_true (List.findIdx_getElem (w := hi))
  refine ⟨?_, by simpa [before, List.getElem?_eq_getElem hi, j] using up⟩
  change G.index (before vs j) ≤ k
  cases h : j with
  | zero => simp [before, bottom]
  | succ t =>
    have ht : t < vs.findIdx (fun top => decide (k < G.index top)) := by change t < j; omega
    have htl : t < vs.length := ht.trans_le List.findIdx_le_length
    have hno := List.not_of_lt_findIdx ht
    simpa [before, List.getElem?_eq_getElem htl] using (of_decide_eq_false hno : ¬ k < G.index vs[t])

theorem grid_entry_rise (M : HeightModel) (adm : Admissible M) (x : Expr) (c : Column)
    (hc : c ∈ x.columns) (ad : Admitted M c.entries) (j : Nat) (hj : j < c.entries.length) :
    (nativeGrid M adm x).index (before (columnVerticals c) j) <
      (nativeGrid M adm x).index (before (columnVerticals c) (j+1)) := by
  apply (valid_boundary_lt (s := endpoints M x) (by simp [endpoints])
    (present_before M adm x hc ad j).2 (present_before M adm x hc ad (j+1)).2).mp
  rw [before_height M c ad j hj.le, before_height M c ad (j+1) hj, entryStart_succ M _ _ hj]
  exact lt_add_of_pos_right _ (adm.positive _ (ad _ (List.getElem_mem ..)))

theorem starts_at_index (M : HeightModel) (adm : Admissible M) (x : Expr) {pos : Vertical}
    (hp : (nativeGrid M adm x).present pos)
    (h : (nativeGrid M adm x).index pos < (endpoints M x).card) :
    (starts (endpoints M x))[(nativeGrid M adm x).index pos]'(by simpa using h) = wordHeight M pos := by
  have bound : boundaryIndex (endpoints M x) (wordHeight M pos) < (starts (endpoints M x)).length :=
    (length_starts _).symm ▸ h
  change (starts _)[boundaryIndex (endpoints M x) (wordHeight M pos)]'bound = _
  rcases hp.2 with hz | hm
  · simp [hz, boundaryIndex, starts, endpoints]
  · have any (s : Finset Ordinal) (t : Ordinal) (mem : t ∈ s)
        (bound : boundaryIndex s t < (starts s).length) :
        (starts s)[boundaryIndex s t] = t := by
      obtain ⟨j, rfl⟩ := upper_of_mem mem
      simp [boundaryIndex_upper, starts]
    exact any _ _ hm bound

theorem read_at_pos (M : HeightModel) (adm : Admissible M) (x : Expr) (i : Nat)
    (hi : i < x.columns.length) (ad : Admitted M x.columns[i].entries) {pos : Vertical}
    (present : (nativeGrid M adm x).present pos)
    (live : (nativeGrid M adm x).index pos < (endpoints M x).card) :
    (x.columns[i].entries[indexAfter (columnVerticals x.columns[i]) pos]?.map Prod.fst).getD 0 =
      value (sourceMatrix M x) ((nativeGrid M adm x).index pos) i := by
  rw [lookup_profile M adm.positive _ ad pos present.1, source_value M x _ _ hi live,
    starts_at_index M adm x present live]

end
end TBMS.Bands
