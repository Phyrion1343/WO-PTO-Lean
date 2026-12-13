import TBMS.GridSupport
import Mathlib.Order.Interval.Finset.Fin

/-! How an inclusion of finite endpoint sets acts on the rows of the
sampled matrix. Empty bands at the top are handled by the padded value zero. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

noncomputable section

def inclusion {s t : Finset Ordinal} (sub : s ⊆ t) (i : Fin s.card) : Fin t.card :=
  (t.orderIsoOfFin rfl).symm ⟨upper s i,sub (upper_mem s i)⟩

theorem upper_inclusion {s t : Finset Ordinal} (sub : s ⊆ t) (i : Fin s.card) :
    upper t (inclusion sub i) = upper s i :=
  congrArg Subtype.val ((t.orderIsoOfFin rfl).apply_symm_apply _)

theorem inclusion_strict {s t : Finset Ordinal} (sub : s ⊆ t) : StrictMono (inclusion sub) :=
  fun _ _ h => (t.orderIsoOfFin rfl).symm.strictMono (upper_increasing s h)

def project {s t : Finset Ordinal} (sub : s ⊆ t) (k : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin s.card => (inclusion sub i).val < k).card

theorem project_zero {s t : Finset Ordinal} (sub : s ⊆ t) : project sub 0 = 0 := by simp [project]

theorem project_at {s t : Finset Ordinal} (sub : s ⊆ t) (i : Fin s.card) :
    project sub (inclusion sub i).val = i.val := by
  have eq : (Finset.univ.filter fun j : Fin s.card => (inclusion sub j).val < (inclusion sub i).val)
      = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    exact (inclusion_strict sub).lt_iff_lt
  rw [project,eq]
  simp

theorem project_le_iff {s t : Finset Ordinal} (sub : s ⊆ t) (j : Nat) (i : Fin s.card) :
    project sub j ≤ i.val ↔ j ≤ (inclusion sub i).val := by
  have mono : Monotone (project sub) := by
    intro a b hab
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hx).2).trans_le hab⟩
  constructor
  · contrapose!
    intro h
    have subset : Finset.Iic i ⊆ Finset.univ.filter (fun k : Fin s.card => (inclusion sub k).val < j) := by
      intro k hk
      have le : (inclusion sub k).val ≤ (inclusion sub i).val :=
        (inclusion_strict sub).monotone (Finset.mem_Iic.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le.trans_lt h⟩
    simpa [project] using Finset.card_le_card subset
  · intro h
    exact (mono h).trans_eq (project_at sub i)

theorem project_le_card {s t : Finset Ordinal} (sub : s ⊆ t) (j : Nat) :
    project sub j ≤ s.card := by
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

theorem project_step {s t : Finset Ordinal} (sub : s ⊆ t) (k : Nat) :
    project sub (k+1) = project sub k ∨ project sub (k+1) = project sub k + 1 := by
  classical
  by_cases h : ∃ i : Fin s.card, (inclusion sub i).val = k
  · obtain ⟨i,rfl⟩ := h
    right
    rw [project_at]
    have eq : (Finset.univ.filter fun j : Fin s.card => (inclusion sub j).val < (inclusion sub i).val+1)
        = Finset.Iic i := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iic,Nat.lt_succ_iff]
      exact (inclusion_strict sub).le_iff_le
    rw [project,eq]
    simp
  · left
    unfold project
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have ne : (inclusion sub j).val ≠ k := fun eqn => h ⟨j,eqn⟩
    omega

/-- A coefficient does not change between two probes if they are on the
same side of all the stored upper endpoints, including limit endpoints. -/
theorem profile_congr_of_end_tests (M : HeightModel) (es : List Entry) (a b : Ordinal)
    (eq : ∀ j < es.length, (a < entryStart M es (j+1) ↔ b < entryStart M es (j+1))) :
    profile M es a = profile M es b := by
  induction es generalizing a b with
  | nil => rfl
  | cons e es ih =>
    have e0 : a < M.height e.2 ↔ b < M.height e.2 := by
      simpa [entryStart,wordHeight] using eq 0 (by simp)
    change (if a < M.height e.2 then e.1 else _) = (if b < M.height e.2 then e.1 else _)
    by_cases ha : a < M.height e.2
    · rw [if_pos ha, if_pos (e0.mp ha)]
    · have hb := mt e0.mpr ha
      rw [if_neg ha,if_neg hb]
      apply ih
      intro j hj
      rw [Ordinal.sub_lt_of_le (le_of_not_gt ha), Ordinal.sub_lt_of_le (le_of_not_gt hb)]
      simpa [entryStart,wordHeight] using eq (j+1) (by simpa using hj)

theorem sample_refines {M : HeightModel} {x : Expr} (ad : ∀ c ∈ x.columns, Admitted M c.entries)
    {s t : Finset Ordinal} (s0 : 0 ∉ s) (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t)
    (j : Fin t.card) (inside : project sub j.val < s.card) (c : Column) (hc : c ∈ x.columns) :
    profile M c.entries ((starts t)[j.val]'(by simp)) =
      profile M c.entries ((starts s)[project sub j.val]'(by simpa using inside)) := by
  apply profile_congr_of_end_tests
  intro k hk
  obtain ⟨v,hv,eq⟩ := columnVerticals_end M c (ad c hc) k hk
  rw [← eq]
  by_cases z : wordHeight M v = 0
  · simp [z]
  have ms := cover (mem_endpoints.mpr ⟨z,c,hc,v,List.mem_of_getElem? hv,rfl⟩)
  obtain ⟨i,hi⟩ := upper_of_mem ms
  have it := upper_inclusion sub i
  rw [start_lt_boundary t0 j (.inr (sub ms)),start_lt_boundary s0 ⟨_,inside⟩ (.inr ms),
    ← hi, ← it, boundaryIndex_upper, it, boundaryIndex_upper]
  simpa only [Nat.lt_succ_iff] using (project_le_iff sub j.val i).symm

theorem project_after {s t : Finset Ordinal} (sub : s ⊆ t) {j : Nat} (hj : t.card ≤ j) :
    project sub j = s.card := by
  rw [project, Finset.filter_true_of_mem]
  · simp
  · exact fun i _ => (inclusion sub i).isLt.trans_le hj

theorem height_zero_or_mem {M : HeightModel} {x : Expr} {c : Column} (hc : c ∈ x.columns) :
    physicalHeight M c = 0 ∨ physicalHeight M c ∈ endpoints M x := by
  cases e : (columnVerticals c).getLast? with
  | none => exact .inl (by simp [physicalHeight,e])
  | some v =>
    simp only [physicalHeight, e, Option.map_some, Option.getD_some]
    by_cases zero : wordHeight M v = 0
    · exact .inl zero
    · obtain ⟨ys,eq⟩ := List.getLast?_eq_some_iff.mp e
      exact .inr (mem_endpoints.mpr ⟨zero,c,hc,v,by simp [eq],rfl⟩)

private theorem sample_above {M : HeightModel} {x : Expr}
    {s t : Finset Ordinal} (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t)
    (j : Fin t.card) (outside : ¬ project sub j.val < s.card) (c : Column) (hc : c ∈ x.columns)
    (ad : Admitted M c.entries) (pos : ∀ e ∈ c.entries, 0 < e.1) :
    profile M c.entries ((starts t)[j.val]'(by simp)) = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [profile_pos_iff M _ pos,← physicalHeight_eq_sum M c ad]
  rcases height_zero_or_mem (M := M) hc with eq | hm
  · simp [eq]
  obtain ⟨i, hi⟩ := upper_of_mem (cover hm)
  rw [start_lt_boundary t0 j (.inr (sub (cover hm))),← hi,← upper_inclusion sub i,boundaryIndex_upper]
  intro h
  have small := (project_le_iff sub j i).mpr (Nat.lt_succ_iff.mp h)
  exact outside (small.trans_lt i.isLt)

private theorem sampled_entry (M : HeightModel) (s : Finset Ordinal) (x : Expr)
    (i : Fin x.columns.length) (j : Nat) :
    entry? (bandMatrix M (starts s) x.columns) i.val j =
      if h : j < s.card then some (profile M x.columns[i.val].entries ((starts s)[j]'(by simpa using h)))
      else none := by
  simp only [entry?,bandMatrix,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,
    Option.bind_some,sampled,List.getElem?_map]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem (show j < (starts s).length by simpa using h)]
  · rename_i h
    simp [List.getElem?_eq_none (show (starts s).length ≤ j by simpa using le_of_not_gt h)]

theorem entryLess_refines {M : HeightModel} {x : Expr}
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (pos : ∀ c ∈ x.columns, ∀ e ∈ c.entries, 0 < e.1)
    {s t : Finset Ordinal} (s0 : 0 ∉ s) (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t)
    (j i k : Nat) :
    entryLess (bandMatrix M (starts t) x.columns) j i k =
      entryLess (bandMatrix M (starts s) x.columns) (project sub j) i k := by
  by_cases hi : i < x.columns.length
  · by_cases hk : k < x.columns.length
    · have get (ss : Finset Ordinal) (l : Nat) (i : Nat) (h : i < x.columns.length) :=
        sampled_entry M ss x ⟨i,h⟩ l
      unfold entryLess
      simp only [get t j i hi,get t j k hk,get s _ i hi,get s _ k hk]
      by_cases hj : j < t.card
      · by_cases small : project sub j < s.card
        · simp only [hj,small,↓reduceDIte]
          rw [sample_refines ad s0 t0 cover sub ⟨j,hj⟩ small _ (List.getElem_mem hi),
            sample_refines ad s0 t0 cover sub ⟨j,hj⟩ small _ (List.getElem_mem hk)]
        · simp only [hj,small,↓reduceDIte]
          have hz (i : Fin x.columns.length) := sample_above t0 cover sub ⟨j,hj⟩ small x.columns[i.val]
            (List.getElem_mem ..) (ad _ (List.getElem_mem ..)) (pos _ (List.getElem_mem ..))
          simp [hz ⟨i,hi⟩,hz ⟨k,hk⟩]
      · simp [hj,project_after sub (le_of_not_gt hj)]
    · have off (ss : Finset Ordinal) (r : Nat) :
          entry? (bandMatrix M (starts ss) x.columns) k r = none := by
        simp [entry?,bandMatrix,List.getElem?_eq_none (le_of_not_gt hk)]
      unfold entryLess
      rw [off,off]
      split <;> split <;> first | rfl | contradiction
  · simp [entryLess,entry?,bandMatrix,List.getElem?_eq_none (le_of_not_gt hi)]

theorem ancestor_refines {M : HeightModel} {x : Expr}
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (pos : ∀ c ∈ x.columns, ∀ e ∈ c.entries, 0 < e.1)
    {s t : Finset Ordinal} (s0 : 0 ∉ s) (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t)
    (j i k : Nat) :
    isAncestor (bandMatrix M (starts t) x.columns) j i k =
      isAncestor (bandMatrix M (starts s) x.columns) (project sub j) i k :=
  isAncestor_refinement _ (by simp [bandMatrix]) (project_zero sub) (project_step sub)
    (entryLess_refines ad pos s0 t0 cover sub) j i k

theorem value_refines {M : HeightModel} {x : Expr}
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (pos : ∀ c ∈ x.columns, ∀ e ∈ c.entries, 0 < e.1)
    {s t : Finset Ordinal} (s0 : 0 ∉ s) (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t)
    (j i : Nat) :
    value (bandMatrix M (starts t) x.columns) j i =
      value (bandMatrix M (starts s) x.columns) (project sub j) i := by
  by_cases hi : i < x.columns.length
  · unfold value
    rw [sampled_entry M t x ⟨i,hi⟩,sampled_entry M s x ⟨i,hi⟩]
    by_cases hj : j < t.card
    · by_cases small : project sub j < s.card
      · simp only [hj,small,↓reduceDIte,Option.getD_some]
        exact sample_refines ad s0 t0 cover sub ⟨j,hj⟩ small _ (List.getElem_mem hi)
      · simp only [hj,small,↓reduceDIte,Option.getD_some,Option.getD_none]
        exact sample_above t0 cover sub ⟨j,hj⟩ small _ (List.getElem_mem hi)
          (ad _ (List.getElem_mem hi)) (pos _ (List.getElem_mem hi))
    · simp [hj,project_after sub (le_of_not_gt hj)]
  · simp [value,entry?,bandMatrix,List.getElem?_eq_none (le_of_not_gt hi)]

theorem unit_refines {M : HeightModel} {x : Expr}
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (pos : ∀ c ∈ x.columns, ∀ e ∈ c.entries, 0 < e.1)
    {s t : Finset Ordinal} (s0 : 0 ∉ s) (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t) (j : Nat) :
    UnitRow (bandMatrix M (starts t) x.columns) j ↔
      UnitRow (bandMatrix M (starts s) x.columns) (project sub j) := by
  let fine := bandMatrix M (starts t) x.columns
  let coarse := bandMatrix M (starts s) x.columns
  have hp : parent j fine = parent (project sub j) coarse :=
    parent_refinement _ (by simp [bandMatrix]) (project_zero sub) (project_step sub)
      (entryLess_refines ad pos s0 t0 cover sub) j
  have hv : value fine j = value coarse (project sub j) :=
    funext (value_refines ad pos s0 t0 cover sub j)
  change (∀ c, value fine j c = (parent j fine c).elim 0 _) ↔
    (∀ c, value coarse (project sub j) c = (parent (project sub j) coarse c).elim 0 _)
  rw [hp,hv]

theorem upper_le_project {s t : Finset Ordinal} (sub : s ⊆ t) (j : Fin t.card)
    (inside : project sub j.val < s.card) :
    upper t j ≤ upper s ⟨project sub j.val,inside⟩ := by
  let row : Fin s.card := ⟨project sub j.val,inside⟩
  rw [← upper_inclusion sub row]
  apply (upper_increasing t).monotone
  exact (project_le_iff sub j row).mp le_rfl

/-- Every coarse row is tested by an actual fine row. Rows beyond the
stored array have no entries and hence satisfy the unit equation. -/
theorem unit_coarsen {M : HeightModel} {x : Expr}
    (ad : ∀ c ∈ x.columns, Admitted M c.entries)
    (pos : ∀ c ∈ x.columns, ∀ e ∈ c.entries, 0 < e.1)
    {s t : Finset Ordinal} (s0 : 0 ∉ s) (t0 : 0 ∉ t) (cover : endpoints M x ⊆ s) (sub : s ⊆ t)
    (fine : ∀ j, UnitRow (bandMatrix M (starts t) x.columns) j) :
    ∀ j, UnitRow (bandMatrix M (starts s) x.columns) j := by
  intro j
  by_cases hj : j < s.card
  · let row : Fin s.card := ⟨j,hj⟩
    have h := (unit_refines ad pos s0 t0 cover sub (inclusion sub row).val).mp (fine _)
    rwa [project_at] at h
  · have off (i : Nat) : entry? (bandMatrix M (starts s) x.columns) i j = none := by
      by_cases hi : i < x.columns.length
      · rw [sampled_entry M s x ⟨i,hi⟩]
        simp [hj]
      · simp [entry?,bandMatrix,List.getElem?_eq_none (le_of_not_gt hi)]
    intro i
    have no : parent j (bandMatrix M (starts s) x.columns) i = none := by
      cases hp : parent j (bandMatrix M (starts s) x.columns) i with
      | none => rfl
      | some k =>
        obtain ⟨_,_,_,eqn,_⟩ := parent_some_entry_lt hp
        simp [off] at eqn
    simp [value,no,off]

end
end TBMS.Geometry
