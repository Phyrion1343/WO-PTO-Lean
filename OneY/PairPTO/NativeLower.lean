import OneY.PairPTO.NativeScore
import OneY.LowerCopyPseudoOutside
import OneY.RootIndexed.CopyCoordinates
import OneY.Prefix

/-!
# Exact score of old names on the lower layers

The bottom rows, including the floor itself, have the same ancestry
between selected old columns. At the copied cut there can be extra
unselected ancestors. Comparability at the old last column removes
exactly this exception. Above the floor the copied cone shifts uniformly.
-/

namespace OneY.PairPTO.Native

open RootIndexed

variable (C : LowerCopy.Context) {x y q i k : Nat}

theorem lower_anc_prefix (hy : y ≤ C.coordinates.x) :
    (C.row q).Ancestor x y ↔ (C.mountain.row q).Ancestor x y :=
  ParentForest.ancestor_prefix_iff _ _ (C.coordinates.x+1)
    (fun _ h => C.parent_original (Nat.le_of_lt_succ h)) (Nat.lt_succ_of_le hy)

theorem lower_prefix (hy : y ≤ C.coordinates.x) :
    score C.toRowMountain x y = score C.mountain x y := by
  by_cases e : x = y
  · subst x
    rw [score_diag,score_diag,C.toRowMountain_height,C.height_original hy]
  have h : ∀ r, r < score C.toRowMountain x y ↔ r < score C.mountain x y := by
    intro r
    rw [score_iff _ e,score_iff _ e,C.toRowMountain_row]
    exact lower_anc_prefix C hy
  have := h (score C.toRowMountain x y)
  have := h (score C.mountain x y)
  omega

theorem lower_cut : C.coordinates.parentCopy 1 C.coordinates.y = C.coordinates.x := by
  rw [C.coordinates.parentCopy_bad 1 (Nat.le_refl _),Nat.one_mul,C.coordinates.root_add_length]

theorem lower_seam (_hx : x < C.coordinates.x) :
    score C.toRowMountain x (C.coordinates.parentCopy 1 C.coordinates.y) =
      score C.mountain x C.coordinates.x := by
  rw [lower_cut C, lower_prefix C (Nat.le_refl _)]

theorem lower_inj {a b : Nat} (h : C.coordinates.parentCopy 1 a = C.coordinates.parentCopy 1 b) :
    a = b := by
  unfold CopyCoordinates.Context.parentCopy at h
  split at h <;> split at h <;> omega

theorem lower_anc_cut (hq : q ≤ C.floor) :
    (C.mountain.row q).Ancestor C.coordinates.y C.coordinates.x := by
  rcases Nat.eq_or_lt_of_le hq with rfl|lt
  · rcases (C.mountain.rootAt_eq_iff_path (r := C.floor) rfl).mp C.last_root with h|e
    · exact h
    · have := C.coordinates.root_lt_last
      omega
  · exact C.root_ancestor_last_low lt

theorem lower_parent (hq : q ≤ C.floor) (hy : y ≤ C.coordinates.x)
    (hne : y ≠ C.coordinates.y) :
    C.parent q (C.coordinates.parentCopy 1 y) =
      ((C.mountain.row q).parent y).map (C.coordinates.parentCopy 1) := by
  by_cases hc : C.InCone y
  · have hcy := C.root_le_of_inCone hc
    have hlt : C.coordinates.y < y := by omega
    rw [C.coordinates.parentCopy_bad 1 hcy]
    change C.parent q (C.coordinates.encode y 1) = _
    rcases Nat.eq_or_lt_of_le hq with rfl|l
    · rw [C.parent_encode_reference hlt hy hc 1 (Nat.le_refl _) (Nat.le_add_right _ _)]
      cases h : (C.mountain.row C.floor).parent y with
      | none => rfl
      | some p =>
        simp only [Option.map_some,C.coordinates.parentCopy_bad 1
          (C.root_le_of_inCone (C.high_parent_inCone hc (Nat.le_refl _) h))]
    · exact C.parent_encode_low hlt hy l 1
  · exact C.parent_outside_all hy hc 1

theorem lower_low (hq : q ≤ C.floor) (hy : y ≤ C.coordinates.x) :
    (C.row q).Ancestor (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y) ↔
      (C.mountain.row q).Ancestor x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : y = C.coordinates.y
    · subst y
      rw [lower_cut C]
      constructor
      · intro path
        have hlt := path.lt
        have hx : x < C.coordinates.y := by
          rcases Nat.lt_or_ge x C.coordinates.y with l|g
          · exact l
          · rw [C.coordinates.parentCopy_bad 1 g, Nat.one_mul] at hlt
            have := C.coordinates.root_add_length
            omega
        rw [C.coordinates.parentCopy_good 1 hx] at path
        have old := (lower_anc_prefix C (Nat.le_refl _)).mp path
        exact ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
          (C.mountain.row q).parent_left (ParentForest.ancestor_to_zeroY old)
          (ParentForest.ancestor_to_zeroY (lower_anc_cut C hq)) hx)
      · intro path
        rw [C.coordinates.parentCopy_good 1 path.lt]
        exact C.prefix_ancestor (path.trans (lower_anc_cut C hq)) (Nat.le_refl _)
    have parent := lower_parent C hq hy e
    constructor
    · intro h
      cases h with
      | direct hp =>
        change C.parent q _ = _ at hp
        rw [parent] at hp
        obtain ⟨a,pa,eq⟩ := Option.map_eq_some_iff.mp hp
        rw [← lower_inj C eq]
        exact .direct pa
      | @step p _ path hp =>
        change C.parent q _ = _ at hp
        rw [parent] at hp
        obtain ⟨a,pa,eq⟩ := Option.map_eq_some_iff.mp hp
        rw [← eq] at path
        have l := (C.mountain.row q).parent_left pa
        exact .step ((ih a l (by omega)).mp path) pa
    · intro h
      cases h with
      | direct hp =>
        apply ParentForest.Ancestor.direct
        change C.parent q _ = _
        rw [parent,hp]
        rfl
      | @step p _ path hp =>
        have l := (C.mountain.row q).parent_left hp
        apply ParentForest.Ancestor.step ((ih p l (by omega)).mpr path)
        change C.parent q _ = _
        rw [parent,hp]
        rfl

theorem lower_lift (hq : C.floor ≤ q) (hy : y ≤ C.coordinates.x) (cone : C.InCone y) :
    (C.row (q+C.rise)).Ancestor (C.coordinates.parentCopy 1 x)
        (C.coordinates.parentCopy 1 y) ↔ (C.mountain.row q).Ancestor x y := by
  rw [C.coordinates.parentCopy_bad 1 (C.root_le_of_inCone cone)]
  rw [← Nat.one_mul C.rise]
  constructor
  · intro path
    obtain ⟨a,h,eq⟩ := C.lifted_ancestor_preimage hy cone hq 1 path
    have ha := C.root_le_of_inCone (C.high_ancestor_inCone hq cone h)
    rw [← C.coordinates.parentCopy_bad 1 ha] at eq
    rw [lower_inj C eq]
    exact h
  · intro path
    have hx := C.root_le_of_inCone (C.high_ancestor_inCone hq cone path)
    rw [C.coordinates.parentCopy_bad 1 hx]
    exact C.lifted_ancestor_copy hq cone path hy 1

theorem lower_outside (hy : y ≤ C.coordinates.x) (out : ¬C.InCone y) :
    (C.row q).Ancestor (C.coordinates.parentCopy 1 x)
        (C.coordinates.parentCopy 1 y) ↔ (C.mountain.row q).Ancestor x y := by
  rcases Nat.lt_or_ge q C.floor with lt|ge
  · exact lower_low C (Nat.le_of_lt lt) hy
  constructor
  · intro path
    obtain ⟨a,h,eq⟩ := C.outside_ancestor_preimage hy out ge 1 path
    rw [lower_inj C eq]
    exact h
  · intro path
    exact C.outside_ancestor_copy ge out path hy 1

theorem lower_branch (lo : i < k) :
    Score.branch (score C.mountain) C.coordinates.y k i x ↔ C.InCone x := by
  unfold Score.branch
  constructor
  · rintro ⟨_,le,h⟩
    have eq := Nat.le_antisymm
      ((score_valid C.mountain (x+1)).bound_le le (Nat.lt_succ_self _)) h
    exact (C.mountain.vertex_iff _ _).mp
      ((full_iff C.mountain _ _).mp eq)
  · intro h
    have eq := (full_iff C.mountain _ _).mpr ((C.mountain.vertex_iff _ _).mpr h)
    exact ⟨lo, C.root_le_of_inCone h, Nat.le_of_eq eq.symm⟩

theorem lower_delta :
    score C.mountain C.coordinates.x C.coordinates.x -
      score C.mountain C.coordinates.y C.coordinates.y = C.rise := by
  rw [score_diag,score_diag]
  unfold LowerCopy.Context.rise LowerCopy.Context.floor
  omega

theorem lower_below (hxy : x < y) (hy : y ≤ C.coordinates.x)
    (small : score C.mountain x y ≤ C.floor) :
    score C.toRowMountain (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y) =
      score C.mountain x y := by
  have ne := Nat.ne_of_lt (parentCopy_strict_mono C.coordinates 1 hxy)
  have h : ∀ r, r ≤ C.floor →
      (r < score C.toRowMountain (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y)
      ↔ r < score C.mountain x y) := by
    intro r hr
    rw [score_iff _ ne,score_iff _ (Nat.ne_of_lt hxy),C.toRowMountain_row]
    exact lower_low C hr hy
  have := h _ small
  have := h (score C.mountain x y-1) (by omega)
  omega

theorem lower_raised (hxy : x < y) (hy : y ≤ C.coordinates.x) (cone : C.InCone y)
    (large : C.floor < score C.mountain x y) :
    score C.toRowMountain (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y) =
      score C.mountain x y + C.rise := by
  have ne := Nat.ne_of_lt (parentCopy_strict_mono C.coordinates 1 hxy)
  have h : ∀ r, C.floor ≤ r →
      (r+C.rise < score C.toRowMountain (C.coordinates.parentCopy 1 x)
          (C.coordinates.parentCopy 1 y) ↔ r < score C.mountain x y) := by
    intro r hr
    rw [score_iff _ ne,score_iff _ (Nat.ne_of_lt hxy),C.toRowMountain_row]
    exact lower_lift C hr hy cone
  have := h _ (Nat.le_of_lt large)
  have := h (score C.mountain x y-1) (by omega)
  omega

theorem lower_old_le (hxy : x ≤ y) (hy : y ≤ C.coordinates.x) (lo : i < k) :
    score C.toRowMountain (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y) =
      Score.updated (score C.mountain) C.coordinates.y C.coordinates.x k i x y := by
  unfold Score.updated
  rw [lower_delta C]
  simp only [lower_branch C lo,score_diag C.mountain C.coordinates.y]
  change _ = if C.InCone x ∧ C.floor+1 ≤ score C.mountain x y then
    score C.mountain x y+C.rise else score C.mountain x y
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · rw [score_diag,score_diag,C.toRowMountain_height,C.height_parentCopy hy,Nat.one_mul]
    by_cases h : C.InCone x
    · rw [if_pos h, if_pos ⟨h,Nat.succ_le_succ h.1⟩]
      omega
    · rw [if_neg h, if_neg (fun a => h a.1)]
  by_cases small : score C.mountain x y ≤ C.floor
  · rw [if_neg (by omega : ¬(C.InCone x ∧ C.floor+1 ≤ score C.mountain x y))]
    exact lower_below C lt hy small
  have high : C.floor < score C.mountain x y := by omega
  have old := (score_iff C.mountain (Nat.ne_of_lt lt)).mp high
  by_cases cone : C.InCone y
  · have hx := C.high_ancestor_inCone (Nat.le_refl _) cone old
    rw [if_pos ⟨hx,high⟩]
    exact lower_raised C lt hy cone high
  · have out := C.high_ancestor_outside (Nat.le_refl _) cone old
    rw [if_neg (fun a => out a.1)]
    have h : ∀ r,
        (r < score C.toRowMountain (C.coordinates.parentCopy 1 x)
            (C.coordinates.parentCopy 1 y) ↔ r < score C.mountain x y) := by
      intro r
      rw [score_iff _ (Nat.ne_of_lt (parentCopy_strict_mono C.coordinates 1 lt)),
        score_iff _ (Nat.ne_of_lt lt),C.toRowMountain_row]
      exact lower_outside C hy cone
    have := h (score C.toRowMountain (C.coordinates.parentCopy 1 x)
      (C.coordinates.parentCopy 1 y))
    have := h (score C.mountain x y)
    omega

theorem lower_old (hxy : x ≤ y) (hy : y < C.coordinates.x) (lo : i < k) :
    score C.toRowMountain (C.coordinates.parentCopy 1 x) (C.coordinates.parentCopy 1 y) =
      Score.updated (score C.mountain) C.coordinates.y C.coordinates.x k i x y :=
  lower_old_le C hxy (Nat.le_of_lt hy) lo

end OneY.PairPTO.Native
