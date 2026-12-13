import OneY.PairPTO.NativeControl
import OneY.TerminalCopyDepths
import OneY.TerminalCopyRoots

/-!
# The payment layer of a real 1-Y expansion

The seam inherits the endpoint's parents below the chosen row and
the cut's parents from that row upwards. In the first case a path may
pass through the previous block. Its early ancestors are exactly those
of the cut, since the cut is an ancestor of the endpoint on that row.
-/

namespace OneY.PairPTO.Native

variable (C : TerminalCopy.Context) {x y r : Nat}

private theorem cut_image :
    C.coordinates.parentCopy 1 C.coordinates.y = C.coordinates.x := by
  rw [C.coordinates.parentCopy_bad 1 (Nat.le_refl _), Nat.one_mul,
    C.coordinates.root_add_length]

private theorem seam_low (hr : r < C.level) :
    (C.row r).Ancestor x C.coordinates.x ↔
      (C.mountain.row r).Ancestor x C.coordinates.x := by
  exact ParentForest.ancestor_prefix_iff _ _ (C.coordinates.x + 1)
    (fun _ lt => C.parent_low_original hr (Nat.le_of_lt_succ lt)) (Nat.lt_succ_self _)

private theorem seam_high (hr : C.level ≤ r) :
    (C.row r).Ancestor x C.coordinates.x ↔
      (C.mountain.row r).Ancestor x C.coordinates.y := by
  have e : (C.mountain.row r).parent C.coordinates.y = (C.row r).parent C.coordinates.x := by
    change _ = C.parent _ _
    simpa only [Nat.one_mul, C.coordinates.root_add_length] using
      (C.parent_root_copy_high hr 1).symm
  exact (parent_ancestors (Nat.le_of_lt C.coordinates.root_lt_last)
    (fun p hp => (C.parent_original hp r).symm) e x).symm

theorem terminal_seam (hc : C.coordinates.y ≤ x) (hx : x < C.coordinates.x) :
    score C.toRowMountain x (C.coordinates.parentCopy 1 C.coordinates.y) =
      min C.level (score C.mountain x C.coordinates.x) := by
  rw [cut_image]
  suffices h : ∀ q, q < score C.toRowMountain x C.coordinates.x ↔
      q < min C.level (score C.mountain x C.coordinates.x) by
    have := h (score C.toRowMountain x C.coordinates.x)
    have := h (min C.level (score C.mountain x C.coordinates.x))
    omega
  intro q
  rw [score_iff _ (Nat.ne_of_lt hx), Nat.lt_min, score_iff _ (Nat.ne_of_lt hx)]
  by_cases lo : q < C.level
  · exact ⟨fun a => ⟨lo, (seam_low C lo).mp a⟩, fun a => (seam_low C lo).mpr a.2⟩
  · exact ⟨fun a => False.elim (Nat.not_lt_of_ge hc
      ((seam_high C (by omega : C.level ≤ q)).mp a).lt), fun a => False.elim (lo a.1)⟩

private theorem anc_reflect (hy : y < C.coordinates.x)
    (a : (C.row r).Ancestor (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y)) :
    (C.mountain.row r).Ancestor x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases root : y = C.coordinates.y
    · subst y
      rw [cut_image] at a
      have early : x < C.coordinates.y := by
        have t := a.lt
        have := C.coordinates.root_add_length
        unfold CopyCoordinates.Context.parentCopy at t
        simp only [Nat.one_mul] at t
        split at t <;> omega
      rw [C.coordinates.parentCopy_good 1 early] at a
      by_cases lo : r < C.level
      · have orig := (seam_low C lo).mp a
        exact ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
          (C.mountain.row r).parent_left (ParentForest.ancestor_to_zeroY orig)
          (ParentForest.ancestor_to_zeroY (C.root_ancestor_last (Nat.le_of_lt lo))) early)
      · exact (seam_high C (by omega)).mp a
    have e : (C.row r).parent (C.coordinates.parentCopy 1 y) =
        ((C.mountain.row r).parent y).map (C.coordinates.parentCopy 1) :=
      C.parent_parentCopy_nonroot hy root 1 r
    cases hp : (C.mountain.row r).parent y with
    | none =>
      rw [hp, Option.map_none] at e
      cases a with
      | direct ha => rw [e] at ha; contradiction
      | step _ ha => rw [e] at ha; contradiction
    | some p =>
      rw [hp, Option.map_some] at e
      rcases ZeroY.Forest.ancestor_eq_or_below_parent e
        (ParentForest.ancestor_to_zeroY a) with eq | path
      · have xp : x = p := by
          unfold CopyCoordinates.Context.parentCopy at eq
          split at eq <;> split at eq <;> omega
        subst p
        exact .direct hp
      · have py := (C.mountain.row r).parent_left hp
        exact .step (ih p py (Nat.lt_trans py hy) (ParentForest.ancestor_of_zeroY path)) hp

theorem terminal_old (hxy : x ≤ y) (hy : y < C.coordinates.x) :
    score C.toRowMountain (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y) =
      score C.mountain x y := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | xy
  · rw [score_diag, score_diag]
    exact congrArg Nat.succ (C.height_parentCopy hy 1)
  have distinct : C.coordinates.parentCopy 1 x ≠ C.coordinates.parentCopy 1 y := by
    unfold CopyCoordinates.Context.parentCopy
    split <;> split <;> omega
  have eq : ∀ q, q < score C.toRowMountain (C.coordinates.parentCopy 1 x)
      (C.coordinates.parentCopy 1 y) ↔ q < score C.mountain x y := by
    intro q
    rw [score_iff _ distinct, score_iff _ (Nat.ne_of_lt xy)]
    exact ⟨anc_reflect C hy, fun a => C.ancestor_parentCopy a hy 1⟩
  have := eq (score C.toRowMountain (C.coordinates.parentCopy 1 x)
    (C.coordinates.parentCopy 1 y))
  have := eq (score C.mountain x y)
  omega

end OneY.PairPTO.Native
