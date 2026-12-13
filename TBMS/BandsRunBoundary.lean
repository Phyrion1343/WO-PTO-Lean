import TBMS.CopyEndpoints

/-! Where a shorter stored head ends just before a taller head (or the end
of the column), at least one operand of the two-pointer merge has the same
boundary. The location is the actual ordinal row, including at limits. -/
namespace TBMS.Bands

open TBMS.Native TBMS.Geometry

noncomputable section

def FirstHeightGE (M : HeightModel) (e : Ordinal) : Vertical → Prop
  | [] => True
  | h::_ => e ≤ M.height h

def RunBoundary (M : HeightModel) (d e t : Ordinal) (start : Ordinal) : Vertical → Prop
  | [] => False
  | h::hs =>
    (start + M.height h = t ∧ M.height h = d ∧ FirstHeightGE M e hs) ∨
    RunBoundary M d e t (start + M.height h) hs

private theorem merge_first_ge (M : HeightModel) (e : Ordinal) (keep : Bool) (xs ys : Vertical)
    (ax : ∀ h ∈ xs, M.admits h) (ay : ∀ h ∈ ys, M.admits h)
    (high : FirstHeightGE M e (mergeHeads keep xs ys)) :
    (ys ≠ [] → FirstHeightGE M e xs) ∧ (xs ≠ [] → FirstHeightGE M e ys) := by
  cases xs with
  | nil => simp [FirstHeightGE]
  | cons a as =>
    cases ys with
    | nil => simp [FirstHeightGE]
    | cons b bs =>
      have ord := M.comparison a b (ax a (.head _)) (ay b (.head _))
      rw [mergeHeads] at high
      cases h : cmp a b with
      | lt =>
        have lt : M.height a < M.height b := by simpa [h] using ord
        have ha : e ≤ M.height a := by simpa [h,FirstHeightGE] using high
        exact ⟨fun _ => ha,fun _ => ha.trans lt.le⟩
      | eq =>
        have eq : M.height a = M.height b := by simpa [h] using ord
        have hb : e ≤ M.height b := by simpa [h,FirstHeightGE] using high
        exact ⟨fun _ => show e ≤ M.height a from eq ▸ hb,fun _ => hb⟩
      | gt =>
        have lt : M.height b < M.height a := by simpa [h] using ord
        have hb : e ≤ M.height b := by simpa [h,FirstHeightGE] using high
        exact ⟨fun _ => hb.trans lt.le,fun _ => hb⟩

theorem runBoundary_merge (M : HeightModel) (d e t start : Ordinal) (keep : Bool)
    (xs ys : Vertical) (ax : ∀ k ∈ xs, M.admits k) (ay : ∀ k ∈ ys, M.admits k)
    (w : RunBoundary M d e t start (mergeHeads keep xs ys)) :
    RunBoundary M d e t start xs ∨ RunBoundary M d e t start ys := by
  cases xs with
  | nil => cases keep <;> simp_all [mergeHeads,RunBoundary]
  | cons a as =>
    cases ys with
    | nil => cases keep <;> simp_all [mergeHeads,RunBoundary]
    | cons b bs =>
      have aa := ax a (.head _)
      have ab := ay b (.head _)
      have ax' : ∀ k ∈ as, M.admits k := fun k hk => ax k (.tail a hk)
      have ay' : ∀ k ∈ bs, M.admits k := fun k hk => ay k (.tail b hk)
      have ord := M.comparison a b aa ab
      rw [mergeHeads] at w
      cases h : cmp a b with
      | lt =>
        have lt : M.height a < M.height b := by simpa [h] using ord
        have shift : start + M.height a + M.height b = start + M.height b := by
          rw [add_assoc,(M.principal b ab).add_eq_right lt]
        simp only [h,RunBoundary] at w
        rcases w with ⟨ht,hd,head⟩ | tail
        · exact .inl (.inl ⟨ht,hd,(merge_first_ge M e keep as (b::bs) ax' ay head).1 (by simp)⟩)
        · rcases runBoundary_merge M d e t _ keep as (b::bs) ax' ay tail with left | right
          · exact .inl (.inr left)
          · exact .inr (by simpa only [RunBoundary,shift] using right)
      | eq =>
        have eq : M.height a = M.height b := by simpa [h] using ord
        simp only [h,RunBoundary] at w
        rcases w with ⟨ht,hd,head⟩ | tail
        · by_cases nonempty : bs = []
          · exact .inr (.inl ⟨ht,hd,by simp [nonempty,FirstHeightGE]⟩)
          · exact .inl (.inl ⟨by simpa [eq] using ht,eq.trans hd,
              (merge_first_ge M e keep as bs ax' ay' head).1 nonempty⟩)
        · rcases runBoundary_merge M d e t _ keep as bs ax' ay' tail with left | right
          · exact .inl (.inr (by simpa only [eq] using left))
          · exact .inr (.inr right)
      | gt =>
        have lt : M.height b < M.height a := by simpa [h] using ord
        have shift : start + M.height b + M.height a = start + M.height a := by
          rw [add_assoc,(M.principal a aa).add_eq_right lt]
        simp only [h,RunBoundary] at w
        rcases w with ⟨ht,hd,head⟩ | tail
        · exact .inr (.inl ⟨ht,hd,(merge_first_ge M e keep (a::as) bs ax ay' head).2 (by simp)⟩)
        · rcases runBoundary_merge M d e t _ keep (a::as) bs ax ay' tail with left | right
          · exact .inl (by simpa only [RunBoundary,shift] using left)
          · exact .inr (.inr right)
termination_by xs.length + ys.length

theorem RunBoundary.le_end {M : HeightModel} {d e t start : Ordinal} {xs : Vertical}
    (h : RunBoundary M d e t start xs) : t ≤ start + wordHeight M xs := by
  induction xs generalizing start with
  | nil => exact h.elim
  | cons a xs ih =>
    rw [wordHeight,← add_assoc]
    rcases h with ⟨rfl,_,_⟩ | h
    · exact le_self_add
    · exact ih h

private theorem truncated_span_le (M : HeightModel) (xs ys : Vertical)
    (ax : ∀ k ∈ xs, M.admits k) (ay : ∀ k ∈ ys, M.admits k) :
    wordHeight M (mergeHeads false xs ys) ≤ wordHeight M ys := by
  cases xs with
  | nil => simp [mergeHeads,wordHeight]
  | cons a as =>
    cases ys with
    | nil => simp [mergeHeads,wordHeight]
    | cons b bs =>
      have ab := ay b (.head _)
      have ord := M.comparison a b (ax a (.head _)) ab
      have ax' : ∀ k ∈ as, M.admits k := fun k hk => ax k (.tail a hk)
      have ay' : ∀ k ∈ bs, M.admits k := fun k hk => ay k (.tail b hk)
      rw [mergeHeads]
      cases h : cmp a b with
      | lt =>
        have lt : M.height a < M.height b := by simpa [h] using ord
        calc
          _ ≤ M.height a + wordHeight M (b::bs) :=
            add_le_add_right (truncated_span_le M as (b::bs) ax' ay) _
          _ = _ := by rw [wordHeight,← add_assoc,(M.principal b ab).add_eq_right lt]
      | eq => exact add_le_add_right (truncated_span_le M as bs ax' ay') _
      | gt => exact add_le_add_right (truncated_span_le M (a::as) bs ax ay') _
termination_by xs.length + ys.length

theorem runBoundary_copy (M : HeightModel) (c : Column) (off : List Entry)
    (cut : Vertical) (w : Nat) (ac : Admitted M c.entries) (ao : Admitted M off)
    (av : ∀ k ∈ cut, M.admits k) (d e t : Ordinal)
    (h : RunBoundary M d e t 0 ((copyColumn c off cut w).entries.map Prod.snd)) :
    RunBoundary M d e t 0 (c.entries.map Prod.snd) ∨ (t ≤ wordHeight M cut ∧
      (RunBoundary M d e t 0 (off.map Prod.snd) ∨ RunBoundary M d e t 0 cut)) := by
  let ah := (admitted_iff_heads M _).mp ac
  let oh := (admitted_iff_heads M _).mp ao
  let merged := mergeHeads false (off.map Prod.snd) cut
  have valid : ∀ k ∈ merged, M.admits k := by
    intro k hk
    rcases merge_mem false _ _ hk with l | r
    · exact oh k l
    · exact av k r
  let scaled := (columnTruncate off cut).map (fun a => (a.1 * w,a.2))
  have words : scaled.map Prod.snd = merged := by
    simp [scaled,merged,List.map_map,Function.comp_def,truncate_heads]
  change RunBoundary M d e t 0 ((Column.ofEntries (columnAdd c.entries scaled)).entries.map Prod.snd) at h
  rw [entries_of_list,add_heads,words] at h
  rcases runBoundary_merge M d e t 0 true _ merged ah valid h with src | copied
  · exact .inl src
  · have bound := copied.le_end
    rw [zero_add] at bound
    exact .inr ⟨bound.trans (truncated_span_le M _ _ oh av),
      runBoundary_merge M d e t 0 false _ _ oh av copied⟩

theorem RunBoundary.canonical_end {M : HeightModel} {d e t start : Ordinal} {xs : Vertical}
    (h : RunBoundary M d e t start xs) (lt : d < e)
    (sorted : xs.Pairwise (fun a b => M.height b ≤ M.height a)) :
    t = start + wordHeight M xs := by
  induction xs generalizing start with
  | nil => exact h.elim
  | cons a xs ih =>
    rw [wordHeight,← add_assoc]
    rcases h with ⟨rfl,ha,hr⟩ | tail
    · cases xs with
      | nil => simp [wordHeight]
      | cons b bs =>
        have less := List.rel_of_pairwise_cons sorted (List.mem_cons_self (a:=b) (l:=bs))
        exact (not_lt_of_ge less (ha ▸ lt.trans_le hr)).elim
    · exact ih tail sorted.tail

end
end TBMS.Bands
