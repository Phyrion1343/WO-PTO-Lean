import TBMS.Floor

/-! Native refinement of a non-ONE height is a single first-drop milestone.
It preserves the fixed physical prefix, agrees below the new endpoint and
can put that endpoint above any smaller floor. -/
namespace TBMS.Floor

open TBMS.Bands TBMS.Native Relation
noncomputable section

private theorem profile_append (M : HeightModel) (a b : List Entry) (t : Ordinal) :
    profile M (a ++ b) t =
      if t < span M a then profile M a t else profile M b (t - span M a) := by
  induction a generalizing t with
  | nil => simp [span,wordHeight]
  | cons e xs ih =>
    change (if t < M.height e.2 then e.1 else profile M (xs ++ b) (t - M.height e.2)) =
      if t < M.height e.2 + span M xs then
        (if t < M.height e.2 then e.1 else profile M xs (t - M.height e.2))
      else profile M b (t - (M.height e.2 + span M xs))
    by_cases ht : t < M.height e.2
    · simp [ht,(ht.trans_le (le_self_add : M.height e.2 ≤ M.height e.2 + span M xs))]
    · simp [ht,ih,Ordinal.sub_lt_of_le (le_of_not_gt ht),Ordinal.sub_sub]

private theorem profile_const (M : HeightModel) (v : Nat) (hs : Vertical) (t : Ordinal) :
    profile M (hs.map (fun h => (v,h))) t = if t < wordHeight M hs then v else 0 := by
  induction hs generalizing t with
  | nil => simp [wordHeight,profile]
  | cons h hs ih =>
    change (if t < M.height h then v else profile M (hs.map _) (t - M.height h)) =
      if t < M.height h + wordHeight M hs then v else 0
    by_cases ht : t < M.height h
    · simp [ht,ht.trans_le (le_self_add : M.height h ≤ M.height h + wordHeight M hs)]
    · simp [ht,ih,Ordinal.sub_lt_of_le (le_of_not_gt ht)]

theorem threshold_one_eq_span (M : HeightModel) (c : Column) (stored : StoredColumn M c.entries) :
    threshold M c 1 = span M c.entries := by
  have pos (xs : List Entry) (hz : ∀ e ∈ xs, 0 < e.1) (t : Ordinal) :
      0 < profile M xs t ↔ t < span M xs := by
    induction xs generalizing t with
    | nil => simp [profile,span,wordHeight]
    | cons e es ih =>
      change 0 < (if t < M.height e.2 then e.1 else profile M es (t - M.height e.2)) ↔
        t < M.height e.2 + span M es
      by_cases ht : t < M.height e.2
      · simp [ht,hz _ (.head _),ht.trans_le (le_self_add : M.height e.2 ≤ M.height e.2 + span M es)]
      · simp [ht,ih (fun a ha => hz a (.tail _ ha)),Ordinal.sub_lt_of_le (le_of_not_gt ht)]
  exact eq_of_forall_lt_iff fun t => (threshold_spec stored (by decide) _).trans (pos _ stored.positive t)

def refine (c : Column) (v : Nat) (hs : Vertical) : Column :=
  hs.foldl (fun p h => p.snoc v h) c

@[simp] theorem refine_entries (c : Column) (v : Nat) (hs : Vertical) :
    (refine c v hs).entries = c.entries ++ hs.map (fun h => (v,h)) := by
  induction hs generalizing c with
  | nil => simp [refine]
  | cons h hs ih =>
    exact (ih (c.snoc v h)).trans (by simp [Column.entries])

@[simp] theorem span_refine (M : HeightModel) (c : Column) (v : Nat) (hs : Vertical) :
    span M (refine c v hs).entries = span M c.entries + wordHeight M hs := by
  simp [span,List.map_map,Function.comp_def,wordHeight_append]

theorem profile_refine (M : HeightModel) (c : Column) (v : Nat) (hs : Vertical) (t : Ordinal) :
    rows M (refine c v hs) t = if t < span M c.entries then rows M c t else
      if t < span M c.entries + wordHeight M hs then v else 0 := by
  unfold rows
  rw [refine_entries,profile_append,profile_const]
  by_cases ht : t < span M c.entries
  · simp [ht]
  · simp [ht,Ordinal.sub_lt_of_le (le_of_not_gt ht)]

theorem drop_refine {M : HeightModel} {c : Column} {v : Nat} {lo hi : Vertical}
    (hp : 0 < v) (hlt : wordHeight M lo < wordHeight M hi) :
    Drop M (refine c v lo) (refine c v hi) (span M c.entries + wordHeight M lo) := by
  constructor
  · intro s hs
    simp only [profile_refine,if_pos hs,if_pos (hs.trans (add_lt_add_right hlt _))]
  · simp [profile_refine,
      not_lt_of_ge (le_self_add : span M c.entries ≤ span M c.entries + wordHeight M lo),
      add_lt_add_right hlt _,hp]

private theorem not_one {h : Expr} (hne : h ≠ one) : isOne h = false := by
  cases h with
  | nil => rfl
  | snoc x c => cases x <;> cases c <;> simp_all [isOne,one]

theorem refine_edge {M : HeightModel} {h : Expr} {a : Acc FiniteStep h}
    (cuts : HeightCuts M h a) (hne : h ≠ one)
    (W : Expr) (c : Column) (v n : Nat) :
    FiniteStep (W.snoc (refine c v (toVertical (cuts.child n)))) (W.snoc (c.snoc v h)) := by
  apply Step.finite _ _ n (by simp)
  simp [fs,not_one hne,cuts.fs_eq,refine,replaceHeight]

/-- The local limit-branch descent and its actual native path. No relation
between the two physical columns other than the specified FS is assumed. -/
theorem limit_milestone {M : HeightModel} (adm : Admissible M) {h : Expr}
    (hc : M.admits h) (hne : h ≠ one) (W : Expr) (c : Column) (v : Nat)
    (hp : 0 < v) {η : Ordinal} (below : η < span M c.entries + M.height h) :
    ∃ (next : Column) (β : Ordinal), η < β ∧
      FiniteStep (W.snoc next) (W.snoc (c.snoc v h)) ∧ Drop M next (c.snoc v h) β := by
  obtain ⟨cuts⟩ := adm.cuts h hc hne
  have rank := adm.faithful h hc
  have chooseCut : ∃ n, η < span M c.entries + wordHeight M (toVertical (cuts.child n)) := by
    by_cases early : η < span M c.entries
    · exact ⟨0,early.trans_le le_self_add⟩
    · have after := le_of_not_gt early
      obtain ⟨n,hn⟩ := cuts_cofinal cuts (rank ▸ (Ordinal.sub_lt_of_le after).mpr below)
      exact ⟨n,(Ordinal.sub_lt_of_le after).mp hn⟩
  obtain ⟨n,hn⟩ := chooseCut
  have short : wordHeight M (toVertical (cuts.child n)) < wordHeight M [h] := by
    simpa [wordHeight,rank] using cut_below cuts n
  exact ⟨_,_,hn,refine_edge cuts hne W c v n,drop_refine (c := c) hp short⟩

/-- The smaller genuine limit child is the literal result of restricting the
larger child to the former endpoint. A local floor theorem therefore gives a
nonempty path for adjacent (and indeed arbitrary strictly ordered) indices. -/
theorem nested_limit_cuts {M : HeightModel} (adm : Admissible M) (W : Expr)
    (D : Column → Prop) (stored : ∀ c, D c → StoredColumn M c.entries)
    (milestones : ∀ η q, D q → η < threshold M q 1 →
      ∃ c β, D c ∧ TransGen FiniteStep (W.snoc c) (W.snoc q) ∧ η ≤ β ∧ Drop M c q β)
    {h : Expr} {a : Acc FiniteStep h} (cuts : HeightCuts M h a) (c : Column) (v i j : Nat)
    (hp : 0 < v) (hij : i < j)
    (typed : ∀ n, D (refine c v (toVertical (cuts.child n)))) :
    TransGen FiniteStep (W.snoc (refine c v (toVertical (cuts.child i))))
      (W.snoc (refine c v (toVertical (cuts.child j)))) := by
  let child (n : Nat) := refine c v (toVertical (cuts.child n))
  let η := span M c.entries + wordHeight M (toVertical (cuts.child i))
  have d : Drop M (child i) (child j) η := drop_refine hp (cuts.strict hij)
  have ti : threshold M (child i) 1 = η :=
    (threshold_one_eq_span M _ (stored _ (typed i))).trans (span_refine M _ _ _)
  have path := reachable_floor M W D adm.positive stored (child i) (typed i) η ti (milestones η)
    (child j) (typed j) (fun t ht => (d.before t ht).symm)
  rcases reflTransGen_iff_eq_or_transGen.mp path with same | done
  · have eq : child i = child j := (Expr.snoc.inj same).2.symm
    have contra := d.atRow
    rw [eq] at contra
    exact False.elim (Nat.lt_irrefl _ contra)
  · exact done

end
end TBMS.Floor

