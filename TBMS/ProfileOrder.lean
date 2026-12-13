import TBMS.BandsArithmetic
import TBMS.Comparison

/-! The stored recursive comparison reads the first differing coefficient
of two canonical columns, even if that coefficient occurs at a limit row. -/
namespace TBMS.Bands

open TBMS.Native

structure StoredColumn (M : HeightModel) (es : List Entry) : Prop where
  admitted : Admitted M es
  positive : ∀ e ∈ es, 0 < e.1
  ordered : es.Pairwise (fun a b => b.1 < a.1 ∨ b.1 = a.1 ∧ M.height b.2 ≤ M.height a.2)

private theorem StoredColumn.tail {M : HeightModel} {e : Entry} {es : List Entry}
    (h : StoredColumn M (e :: es)) : StoredColumn M es :=
  ⟨fun a ha => h.admitted a (.tail e ha), fun a ha => h.positive a (.tail e ha), h.ordered.tail⟩

def FirstLess (f g : Ordinal → Nat) : Prop :=
  ∃ t, (∀ u < t, f u = g u) ∧ f t < g t

theorem FirstLess.asymm {f g : Ordinal → Nat} (h : FirstLess f g) : ¬FirstLess g f := by
  obtain ⟨a, ha, hlt⟩ := h
  rintro ⟨b,hb,hgt⟩
  rcases lt_trichotomy a b with e | rfl | e
  · exact (Nat.ne_of_lt hlt) (hb a e).symm
  · exact Nat.lt_asymm hlt hgt
  · exact (Nat.ne_of_lt hgt) (ha b e).symm

private theorem profile_cons (M : HeightModel) (a : Entry) (es : List Entry) (t : Ordinal) :
    profile M (a :: es) t = if t < M.height a.2 then a.1 else profile M es (t - M.height a.2) := rfl

private theorem firstLess_zero {f g : Ordinal → Nat} (h : f 0 < g 0) : FirstLess f g :=
  ⟨0, fun _ h => (not_lt_zero h).elim, h⟩

private theorem firstLess_shift (M : HeightModel) {e : Entry} {xs ys : List Entry}
    (h : FirstLess (profile M xs) (profile M ys)) :
    FirstLess (profile M (e :: xs)) (profile M (e :: ys)) := by
  obtain ⟨d, equal, less⟩ := h
  refine ⟨M.height e.2 + d, ?_, ?_⟩
  · intro t ht
    by_cases before : t < M.height e.2
    · simp [profile_cons, before]
    · simp only [profile_cons, before, ↓reduceIte]
      exact equal _ ((Ordinal.sub_lt_of_le (le_of_not_gt before)).mpr ht)
  · simpa [profile_cons, not_lt_of_ge ((le_self_add : M.height e.2 ≤ M.height e.2 + d)),
      Ordinal.add_sub_cancel] using less

/-- The first drop below coefficient v occurs before a larger additively
principal width b when all entries at value v have width strictly below b. -/
private theorem first_drop (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    {b : Ordinal} (hb : Ordinal.IsPrincipal (· + ·) b) (bpos : 0 < b) (v : Nat) (vp : 0 < v)
    (es : List Entry) (hc : StoredColumn M es) (values : ∀ e ∈ es, e.1 ≤ v)
    (widths : ∀ e ∈ es, e.1 = v → M.height e.2 < b) :
    ∃ d < b, (∀ t < d, profile M es t = v) ∧ profile M es d < v := by
  induction es with
  | nil => exact ⟨0, bpos, fun _ h => (not_lt_zero h).elim, vp⟩
  | cons e es ih =>
    have ep := positive e.2 (hc.admitted e (.head _))
    rcases (values e (.head _)).lt_or_eq with small | eq
    · exact ⟨0, bpos, fun _ h => (not_lt_zero h).elim, by simpa [profile_cons, ep] using small⟩
    · obtain ⟨d, hd, same, drop⟩ := ih hc.tail (fun x hx => values x (.tail e hx))
        (fun x hx => widths x (.tail e hx))
      refine ⟨M.height e.2 + d, hb (widths e (.head _) eq) hd, ?_, ?_⟩
      · intro t ht
        by_cases before : t < M.height e.2
        · simp [profile_cons, before, eq]
        · simp only [profile_cons, before, ↓reduceIte]
          exact same _ ((Ordinal.sub_lt_of_le (le_of_not_gt before)).mpr ht)
      · simpa [profile_cons, not_lt_of_ge ((le_self_add : M.height e.2 ≤ M.height e.2 + d)),
          Ordinal.add_sub_cancel] using drop

private theorem smaller_head (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    {v : Nat} {h k : Expr} {xs ys : List Entry} (hx : StoredColumn M ((v,h)::xs))
    (hk : M.admits k) (lt : M.height h < M.height k) :
    FirstLess (profile M ((v,h)::xs)) (profile M ((v,k)::ys)) := by
  have ord := List.pairwise_cons.mp hx.ordered |>.1
  obtain ⟨d,hd,same,drop⟩ := first_drop M positive (M.principal k hk)
    (positive k hk) v (hx.positive _ (.head _)) _ hx (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_rfl
      · rcases ord a hmem with h | h
        · exact h.le
        · exact h.1.le) (by
      intro a ha av
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact lt
      · rcases ord a hmem with h | h
        · exact (Nat.ne_of_lt h av).elim
        · exact h.2.trans_lt lt)
  refine ⟨d, fun t ht => ?_, ?_⟩
  · rw [same t ht, profile_cons, if_pos (ht.trans hd)]
  · rwa [profile_cons M (v,k) ys, if_pos hd]

private theorem profile_order (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (xs ys : List Entry) (hx : StoredColumn M xs) (hy : StoredColumn M ys) :
    match lexRun (xs.map entryCmp) ys with
    | .lt => FirstLess (profile M xs) (profile M ys)
    | .eq => profile M xs = profile M ys
    | .gt => FirstLess (profile M ys) (profile M xs) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      apply firstLess_zero
      change 0 < profile M (b :: ys) 0
      rw [profile_cons, if_pos (positive _ (hy.admitted b (.head _)))]
      exact hy.positive b (.head _)
  | cons a xs ih =>
    cases ys with
    | nil =>
      apply firstLess_zero
      change 0 < profile M (a :: xs) 0
      rw [profile_cons, if_pos (positive _ (hx.admitted a (.head _)))]
      exact hx.positive a (.head _)
    | cons b ys =>
      rcases a with ⟨v,h⟩
      rcases b with ⟨w,k⟩
      have hh := hx.admitted (v,h) (.head _)
      have hk := hy.admitted (w,k) (.head _)
      have hp := positive h hh
      have kp := positive k hk
      simp only [List.map_cons, lexRun, entryCmp]
      rcases Nat.lt_trichotomy v w with lt | rfl | gt
      · simp only [Nat.compare_eq_lt.mpr lt]
        exact firstLess_zero (by simpa only [profile_cons, if_pos hp, if_pos kp] using lt)
      · simp only [(Nat.compare_eq_eq.mpr (rfl : v = v))]
        have comp := M.comparison h k hh hk
        cases e : cmp h k with
        | lt => exact smaller_head M positive hx hk (by simpa [e] using comp)
        | gt => exact smaller_head M positive hy hh (by simpa [e] using comp)
        | eq =>
          obtain rfl := (cmp_eq_iff h k).mp e
          have tail := ih ys hx.tail hy.tail
          cases t : lexRun (xs.map entryCmp) ys <;> simp only [t] at tail ⊢
          · exact firstLess_shift M tail
          · funext r
            simp only [profile_cons, tail]
          · exact firstLess_shift M tail
      · simp only [Nat.compare_eq_gt.mpr gt]
        exact firstLess_zero (by simpa only [profile_cons, if_pos hp, if_pos kp] using gt)

theorem columnCmp_lt_of_profiles (M : HeightModel)
    (positive : ∀ h, M.admits h → 0 < M.height h) (a b : Column)
    (ha : StoredColumn M a.entries) (hb : StoredColumn M b.entries)
    (h : FirstLess (profile M a.entries) (profile M b.entries)) : columnCmp a b = .lt := by
  rw [columnCmp, column_comparators]
  have spec := profile_order M positive a.entries b.entries ha hb
  cases e : lexRun (a.entries.map entryCmp) b.entries <;> simp only [e] at spec
  · rfl
  · obtain ⟨d,_,hd⟩ := h
    rw [spec] at hd
    exact (Nat.lt_irrefl _ hd).elim
  · exact (h.asymm spec).elim

theorem column_eq_of_profiles (M : HeightModel)
    (positive : ∀ h, M.admits h → 0 < M.height h) (a b : Column)
    (ha : StoredColumn M a.entries) (hb : StoredColumn M b.entries)
    (eqn : ∀ t, profile M a.entries t = profile M b.entries t) : a = b := by
  apply (columnCmp_eq_iff a b).mp
  rw [columnCmp, column_comparators]
  have spec := profile_order M positive a.entries b.entries ha hb
  cases e : lexRun (a.entries.map entryCmp) b.entries <;> simp only [e] at spec
  · obtain ⟨t,_,h⟩ := spec
    exact (Nat.ne_of_lt h (eqn t)).elim
  · rfl
  · obtain ⟨t,_,h⟩ := spec
    exact (Nat.ne_of_lt h (eqn t).symm).elim

end TBMS.Bands

