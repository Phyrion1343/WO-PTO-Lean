import OneY.PairPTO.Power
import OneY.LowerCopyBottom

/-!
# Opening and renewing a geometric port with genuine 1-Y steps

The final gap is two. Before any finite run of preparations, expand
enough copies and cut at a retained seam to supply a tail of the required
length. After the preparations, the first deleted role provides the next
reserve point. We never need a uniform bound on the preparation count.
-/

namespace OneY.PairPTO.Native

open Numeric RootGeometry

variable {s n m B i r x y : Nat} {D : Scores} {f : Nat → Nat} {t : ZeroY.Expr}

theorem gap_two {a : RootedRow} (par : a.row.forest.parent y = some x)
    (ht : 2 ≤ height a.row y) : a.row.value x + 2 ≤ a.row.value y := by
  obtain ⟨p, hp⟩ := (parent_exists_iff_lt_height a.row (a.positive y) 1).mpr (by omega)
  have hv := (rows a.row 1).parent_values hp
  have h2 : 1 < a.row.difference y := Nat.lt_of_le_of_lt hv.1 hv.2
  simp only [Row.difference, par] at h2
  omega

theorem adjacent_parent (t : ZeroY.Expr) (lt : (word t).row.value x < (word t).row.value (x+1)) :
    (word t).row.forest.parent (x+1) = some x := by
  apply (restrictedParent_some_iff linearForest (word t).row.value _ _).mpr
  refine ⟨ZeroY.linearParent_ancestor_of_lt (Nat.lt_succ_self _), (word t).positive x, lt, ?_⟩
  intro p anc _ _
  exact Nat.le_of_lt_succ (ZeroY.Forest.ancestor_lt linearForest.parent_left anc)

/-- Truncate at the private follower, then lower it to a gap of two. -/
theorem sponsor (a : ZeroY.Expr) (hx : x+1 < a.values.length)
    (par : (word a).row.forest.parent (x+1) = some x)
    (ht : 2 ≤ height (word a).row (x+1)) :
    ∃ t, ExpansionPath a t ∧ t.values.length = x+2 ∧
      (word a).row.AgreesBelow (word t).row (x+1) ∧
      (word t).row.forest.parent (x+1) = some x ∧
      (word t).row.value (x+1) = (word t).row.value x + 2 := by
  let b := a.take (x+2)
  have len : b.values.length = x+1+1 := List.length_take.trans (Nat.min_eq_left hx)
  have eq : ∀ j, j < x+2 → a.values[j]? = b.values[j]? :=
    fun _ h => (List.getElem?_take_of_lt h).symm
  have pre := word_agrees eq
  have h := gap_two par ht
  rw [pre.1 (x+1) (by omega)] at h
  obtain ⟨t, path, len', keep, val⟩ := lower_last b len (by omega) h
  have pre' : (word a).row.AgreesBelow (word t).row (x+1) :=
    word_agrees (fun j hj => (eq j (by omega)).trans (keep j hj))
  rw [pre'.1 x (by omega)] at val
  exact ⟨t, (path_take a (x+2)).trans path, len', pre', adjacent_parent t (by omega), val⟩

theorem Live.trim (a : Live s B n D f t) (hm : m < n) :
    ∃ u, ExpansionPath t u ∧ Port s B m D f u := by
  have bound := a.inside hm
  obtain ⟨u, path, len, pre, par, diff⟩ :=
    sponsor t (by omega : f m + 1 < t.values.length) (a.follower hm) (a.height hm)
  have stop : u.values.length - 1 = f m + 1 := by omega
  have prev : u.values.length - 2 = f m := by omega
  refine ⟨u, path, ⟨?_, ?_, ?_, ?_, ?_, fun lt hi => a.separated lt (Nat.lt_trans hi hm)⟩,
    by omega, by rw [stop, prev]; exact par, by rw [stop, prev]; exact diff, ?_⟩
  · refine a.scale.trim (Nat.le_of_lt hm)
      (fun lt hi => a.scale.increasing lt (Nat.lt_trans hi hm)) ?_
    intro k i j _ _ hj
    have := a.separated hj hm
    exact (score_agrees pre (by omega : f j < f m+1) k).symm
  · intro i hi
    have := a.separated hi hm
    omega
  · intro i hi
    have := a.separated hi hm
    rw [← pre.2 (f i+1) (by omega)]
    exact a.follower (Nat.lt_trans hi hm)
  · intro i hi
    have := a.separated hi hm
    rw [← pre.height (by omega : f i+1 < f m+1)]
    exact a.height (Nat.lt_trans hi hm)
  · intro i hi
    rw [stop]
    have sep := a.separated hi hm
    have li := a.active (Nat.lt_trans hi hm)
    have lm := (ParentForest.Ancestor.direct (F := (word t).row.forest)
      (a.follower hm)).trans (a.active hm)
    have anc := ParentForest.ancestor_of_zeroY (F := (word t).row.forest)
      (ZeroY.Forest.ancestor_of_common_target (word t).row.forest.parent_left
        (ParentForest.ancestor_to_zeroY li) (ParentForest.ancestor_to_zeroY lm) sep)
    exact .step (ParentForest.ancestor_prefix_forward _ _ _ pre.2 anc (Nat.lt_succ_self _)) par
  · intro i hi
    rw [prev]
    exact a.separated hi hm

private theorem descent_after {a b d : ZeroY.Expr} (step : Step b a)
    (path : ExpansionPath b d) : StrictDescent d a := by
  rcases path.eq_or_strictDescent with rfl | down
  · exact .single step
  · exact Relation.TransGen.trans down (.single step)

theorem Port.start (hs : 0 < s) (hB : 2 ≤ B) (n : Nat) :
    ∃ t, StrictDescent t (ZeroY.Expr.seed (s+1)) ∧
      Port s B n Scores.initial (fun i => B + 2 * i) t := by
  let N := B + 2 * (n+1)
  have live : Live s B (n+1) Scores.initial (fun i => B + 2 * i) (power s N) := by
    refine ⟨power_models (Nat.le_refl _), ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [power_length]
      unfold N
      omega
    · intro i hi
      exact power_parent hs (by unfold N; omega : B + 2 * i < N) (Nat.zero_le _)
    · intro i hi
      have h : height (word (power s N)).row (B + 2 * i + 1) = B + 2 * i + 1 :=
        power_height hs (by unfold N; omega)
      omega
    · intro i hi
      rw [power_length, Nat.add_sub_cancel]
      exact power_ancestor hs (Nat.le_refl N) (by unfold N; omega) (Nat.zero_le _)
    · intros; omega
  obtain ⟨t, path, port⟩ := live.trim (Nat.lt_succ_self n)
  have first : Step (power s N) (ZeroY.Expr.seed (s+1)) :=
    step_iff_nonempty.mpr ⟨by simp [ZeroY.Expr.seed], N, rfl⟩
  exact ⟨t, descent_after first path, port⟩

/-- When payment occurs strictly above the bottom row the entire bottom
parent chain from the last column to the bad root is copied once in
every retained block, including the seam. -/
theorem expand_bottom_shift {a : RootedRow} {K d : Nat}
    (bad : BadAt a K d x y) (above : 0 < K ∨ 0 < d) {v w : Nat}
    (path : a.row.forest.Ancestor v w) (yv : y ≤ v) (wx : w ≤ x) (b : Nat) :
    ((expandedMountain a bad 0).row 0).Ancestor (v + b * (x-y)) (w + b * (x-y)) := by
  by_cases pos : 0 < K
  · rw [expandedMountain, dif_pos pos]
    let C := badAtLowerContext a bad pos
    change (C.row 0).Ancestor _ _
    rw [C.zero_forest_eq_frameCopy]
    exact FrameCopy.ancestor_same_block C.coordinates _ path yv wx b
  · have hK : K = 0 := by omega
    subst K
    have hd := above.resolve_left pos
    rw [expandedMountain, dif_neg pos, if_pos rfl]
    let C := badAtTerminalContext a bad
    exact C.low_ancestor_same_block hd path yv wx b

theorem Port.bad (a : Port s B n D f t) :
    ∃ z, findBadRoot t.values t.legal (t.values.length - 1) = some z ∧
      (0 < z.layer ∨ 0 < z.row) := by
  cases root : findBadRoot t.values t.legal (t.values.length - 1) with
  | none =>
    have g := (findBadRoot_none_iff _ _ _).mp root
    have h : (word t).row.forest.parent (t.values.length - 1) = none := g
    rw [a.parent] at h
    contradiction
  | some z =>
    refine ⟨z, rfl, ?_⟩
    have h : BadAt (word t) z.layer z.row (t.values.length - 1) z.column :=
      (findBadRoot_sound _ _ _ root).2
    by_cases hl : 0 < z.layer
    · exact Or.inl hl
    by_cases hr : 0 < z.row
    · exact Or.inr hr
    rw [show z.layer = 0 by omega, show z.row = 0 by omega] at h
    have par : (word t).row.forest.parent (t.values.length - 1) = some z.column := h.1
    have val : (word t).row.value (t.values.length - 1) =
        (word t).row.value z.column + 1 := h.2
    rw [Option.some.inj (par.symm.trans a.parent), a.diff] at val
    omega

theorem expand_bottom_prefix {a : RootedRow} {K d : Nat}
    (bad : BadAt a K d x y) (above : 0 < K ∨ 0 < d) (v : Nat) (vx : v ≤ x) :
    ((expandedMountain a bad 0).row 0).parent v = a.row.forest.parent v := by
  rcases Nat.eq_or_lt_of_le vx with rfl | lt
  · by_cases pos : 0 < K
    · rw [expandedMountain, dif_pos pos]
      exact (badAtLowerContext a bad pos).parent_original (Nat.le_refl _)
    · have hK : K = 0 := by omega
      subst K
      have hd := above.resolve_left pos
      rw [expandedMountain, dif_neg pos, if_pos rfl]
      let C := badAtTerminalContext a bad
      have e := C.parent_encode_low C.coordinates.root_lt_last (Nat.le_refl _) hd 0
      simp only [CopyCoordinates.Context.encode, Nat.zero_mul, Nat.add_zero] at e
      have iden : C.coordinates.parentCopy 0 = id := funext C.coordinates.parentCopy_zero
      rw [iden, Option.map_id] at e
      exact e
  · exact expandedMountain_parent_original a bad 0 0 lt

/-- A truncation at a chosen seam keeps the bottom forest of the
expanded mountain up to and including that seam. -/
private theorem keep_bottom (a : ZeroY.Expr) {z : RootAddress}
    (root : findBadRoot a.values a.legal (a.values.length - 1) = some z)
    (N L : Nat) (len : L ≤ (expand a N).values.length) :
    let bad := (findBadRoot_sound _ _ _ root).2
    ∀ v, v < L → ((expandedMountain (word a) bad 0).row 0).parent v =
      (word ((expand a N).take L)).row.forest.parent v := by
  have pre : (word (expand a N)).row.AgreesBelow (word ((expand a N).take L)).row L :=
    word_agrees (fun _ h => (List.getElem?_take_of_lt h).symm)
  intro bad v hv
  have same := expandValues_parent_of_badRoot _ _ N root 0 0 (Nat.lt_of_lt_of_le hv len)
  exact same.symm.trans (pre.2 _ hv)

private theorem connect_tail {g : Nat → Nat} {F : ParentForest} {l a : Nat}
    (h : F.Ancestor a (g 0)) (links : ∀ {i}, i < l → F.Ancestor (g i) (g (i+1))) :
    F.Ancestor a (g l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    exact (ih (fun lt => links (Nat.lt_succ_of_lt lt))).trans (links (Nat.lt_succ_self l))

/-- Choose an arbitrary finite amount of fuel *after* the port was
fixed. The reserve columns are the old last column and its successive
copies. The end word is a genuine strict descendant of the port. -/
theorem Port.fuel (a : Port s B n D f t) (l : Nat) :
    ∃ u, StrictDescent u t ∧ Fuel s B n D f u l := by
  obtain ⟨z, root, above⟩ := a.bad
  let x := t.values.length - 1
  let L := x - z.column
  let g := fun i => x + i * L
  let b := expand t (l + 1)
  let u := b.take (g l + 1)
  have bad : BadAt (word t) z.layer z.row x z.column :=
    (findBadRoot_sound _ _ _ root).2
  have zx : z.column < x := (rows (layers (word t) z.layer).row z.row).forest.parent_left bad.1
  have width : b.values.length = x + (l+1) * L := by
    change (expandValues t.values t.legal (l+1)).length = _
    rw [expandValues_of_badRoot _ _ _ root, reconstructedValues_length]
  have spacious : g l + 1 ≤ b.values.length := by
    unfold g
    rw [width, Nat.succ_mul]
    have hl : 0 < L := Nat.sub_pos_of_lt zx
    omega
  have len : u.values.length = g l + 1 := List.length_take.trans (Nat.min_eq_left spacious)
  have endEq : g l = u.values.length - 1 := by omega
  have inside : x ≤ g l := Nat.le_add_right _ _
  have pre : (word t).row.AgreesBelow (word u).row x := by
    apply word_agrees
    intro i hi
    change t.values[i]? = ((expandValues t.values t.legal (l+1)).take (g l + 1))[i]?
    rw [List.getElem?_take_of_lt (by omega : i < g l + 1)]
    exact (expandValues_prefix _ _ _ hi).symm
  have kept : ∀ v, v < g l + 1 →
      ((expandedMountain (word t) bad 0).row 0).parent v =
        (word u).row.forest.parent v := keep_bottom t root _ _ spacious
  have chain : ∀ {i}, i < l → (word u).row.forest.Ancestor (g i) (g (i+1)) := by
    intro i hi
    have path : (word t).row.forest.Ancestor z.column x :=
      active_parent_layer_ancestor _ bad.1 (Nat.zero_le _)
    have step := expand_bottom_shift bad above path (Nat.le_refl _) (Nat.le_refl _) (i+1)
    have eq : z.column + (i+1) * (x-z.column) = g i := by
      unfold g L
      rw [Nat.succ_mul]
      omega
    rw [eq] at step
    have le : g (i+1) ≤ g l := Nat.add_le_add_left (Nat.mul_le_mul_right L hi) x
    exact ParentForest.ancestor_prefix_forward _ _ _ kept step (Nat.lt_succ_of_le le)
  have start : ∀ {i}, i < n → (word u).row.forest.Ancestor (f i + 1) (g 0) := by
    intro i hi
    have eq : ∀ v, v < x + 1 → (word t).row.forest.parent v =
        (word u).row.forest.parent v := by
      intro v hv
      exact (expand_bottom_prefix bad above v (by omega)).symm.trans (kept v (by omega))
    have g0 : g 0 = x := by simp [g]
    rw [g0]
    exact ParentForest.ancestor_prefix_forward _ _ _ eq (a.active hi) (Nat.lt_succ_self _)
  have step : Step b t := step_iff_nonempty.mpr ⟨by
    intro h
    have := a.positive
    simp [h] at this, l + 1, rfl⟩
  refine ⟨u, descent_after step (path_take _ _), ⟨?_, ?_, ?_, ?_, ?_, a.separated⟩,
    ⟨g, endEq, fun hi => (start hi).lt, chain⟩⟩
  · apply a.scale.transport a.scale.increasing
    intro k i j _ _ hj
    exact (score_agrees pre (Nat.lt_trans (Nat.lt_succ_self _) (a.inside hj)) k).symm
  · intro i hi
    rw [← endEq]
    exact Nat.lt_of_lt_of_le (a.inside hi) inside
  · intro i hi
    rw [← pre.2 _ (a.inside hi)]
    exact a.follower hi
  · intro i hi
    rw [← pre.height (a.inside hi)]
    exact a.height hi
  · intro i hi
    rw [← endEq]
    exact connect_tail (start hi) chain

end OneY.PairPTO.Native
