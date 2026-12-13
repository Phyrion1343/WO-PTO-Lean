import OneY.PairPTO.Payment

/-!
# Native scores on an arbitrary numbered block

The computation is made in the infinite template of the native mountain.
All statements therefore apply simultaneously to every finite copy count.
-/

namespace OneY.PairPTO.Native.Blocks
open RootGeometry RootIndexed

variable {x y q i k p c b : Nat}

theorem inj (Q : CopyCoordinates.Context)
    (eq : Q.parentCopy b x = Q.parentCopy b y) : x = y := by
  unfold CopyCoordinates.Context.parentCopy at eq
  split at eq <;> split at eq <;> omega

/-- Reflect ancestry through a block. Its first column is the only
place where a parent path may leave this block and return to the prefix
by way of intermediate columns. -/
theorem path_iff (F G : ParentForest) (Q : CopyCoordinates.Context) (b : Nat)
    (root : ∀ {p}, p < Q.y → (G.Ancestor p (Q.parentCopy b Q.y) ↔ F.Ancestor p Q.y))
    (par : ∀ {s}, s ≤ y → s ≠ Q.y →
      G.parent (Q.parentCopy b s) = (F.parent s).map (Q.parentCopy b)) :
    G.Ancestor (Q.parentCopy b x) (Q.parentCopy b y) ↔ F.Ancestor x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : y = Q.y
    · subst y
      by_cases h : x < Q.y
      · rw [Q.parentCopy_good b h]
        exact root h
      have g : Q.parentCopy b Q.y ≤ Q.parentCopy b x := by
        rw [Q.parentCopy_bad b (Nat.le_refl _),Q.parentCopy_bad b (Nat.le_of_not_gt h)]
        omega
      exact ⟨fun a => False.elim ((Nat.not_lt_of_ge g) a.lt),fun a => False.elim (h a.lt)⟩
    have hp := par (Nat.le_refl _) e
    have sub (a : Nat) (lt : a < y) :=
      ih a lt (fun {_} le => par (Nat.le_trans le (Nat.le_of_lt lt)))
    constructor
    · intro path
      cases path with
      | direct h =>
        rw [hp] at h
        obtain ⟨a,pa,eq⟩ := Option.map_eq_some_iff.mp h
        rw [← inj Q eq]
        exact .direct pa
      | step path h =>
        rw [hp] at h
        obtain ⟨a,pa,eq⟩ := Option.map_eq_some_iff.mp h
        rw [← eq] at path
        exact .step ((sub a (F.parent_left pa)).mp path) pa
    · intro path
      cases path with
      | direct h =>
        apply ParentForest.Ancestor.direct
        rw [hp,h]
        rfl
      | @step a _ path h =>
        apply ParentForest.Ancestor.step ((sub a (F.parent_left h)).mpr path)
        rw [hp,h]
        rfl

theorem cut_low (F G : ParentForest) (Q : CopyCoordinates.Context) (b : Nat)
    (pre : ∀ p, p < Q.y+1 → G.parent p = F.parent p)
    (anc : ∀ n, G.Ancestor (Q.y+n*Q.length) (Q.x+n*Q.length)) (hp : p < Q.y) :
    G.Ancestor p (Q.parentCopy b Q.y) ↔ F.Ancestor p Q.y := by
  rw [Q.parentCopy_bad b (Nat.le_refl _)]
  induction b with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact ParentForest.ancestor_prefix_iff _ _ _ pre (Nat.lt_succ_self _)
  | succ b ih =>
    rw [show Q.y+(b+1)*Q.length = Q.x+b*Q.length by
      have := Q.root_add_length
      rw [Nat.add_mul,Nat.one_mul]
      omega]
    refine ⟨fun a => ih.mp ?_,fun a => (ih.mpr a).trans (anc b)⟩
    exact ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
      G.parent_left (ParentForest.ancestor_to_zeroY a)
      (ParentForest.ancestor_to_zeroY (anc b)) (by omega))

theorem term_high (C : TerminalCopy.Context) (b : Nat) (hi : C.level ≤ q) :
    (C.row q).Ancestor p (C.coordinates.y+b*C.coordinates.length) ↔
    (C.mountain.row q).Ancestor p C.coordinates.y := by
  have h := parent_ancestors (F := C.row q) (G := C.row q)
    (Nat.le_add_right C.coordinates.y (b*C.coordinates.length))
    (fun _ _ => rfl) ((C.parent_original C.coordinates.root_lt_last q).trans
      (C.parent_root_copy_high hi b).symm) p
  exact h.symm.trans (ParentForest.ancestor_prefix_iff _ _ _
    (fun _ lt => C.parent_original lt q) C.coordinates.root_lt_last)

theorem term_path (C : TerminalCopy.Context) (b : Nat)
    (hy : y < C.coordinates.x ∨ y ≤ C.coordinates.x ∧ q < C.level) :
    (C.row q).Ancestor (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y) ↔
    (C.mountain.row q).Ancestor x y := by
  apply path_iff
  · intro p hp
    rcases Nat.lt_or_ge q C.level with lo|hi
    · exact cut_low _ _ _ _
        (fun _ lt => C.parent_original
          (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ lt) C.coordinates.root_lt_last) q)
        (C.low_ancestor_same_block lo (C.root_ancestor_last (Nat.le_of_lt lo))
            (Nat.le_refl _) (Nat.le_refl _)) hp
    rw [C.coordinates.parentCopy_bad b (Nat.le_refl _)]
    exact term_high C b hi
  · intro s sy ne
    rcases hy with lt | ⟨le,lo⟩
    · exact C.parent_parentCopy_nonroot (Nat.lt_of_le_of_lt sy lt) ne b q
    exact C.parent_low_parentCopy lo (Nat.le_trans sy le) ne b

theorem term_old (C : TerminalCopy.Context) (b : Nat) (xy : x ≤ y) (hy : y < C.coordinates.x) :
    score C.toRowMountain (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y) =
      score C.mountain x y := by
  rcases Nat.eq_or_lt_of_le xy with rfl|lt
  · rw [score_diag,score_diag]
    exact congrArg Nat.succ (C.height_parentCopy hy b)
  apply score_ext
  intro r
  rw [score_iff _ (Nat.ne_of_lt (parentCopy_strict_mono _ _ lt)),score_iff _ (Nat.ne_of_lt lt)]
  exact term_path C b (.inl hy)

theorem term_seam (C : TerminalCopy.Context) (b : Nat)
    (hc : C.coordinates.y ≤ x) (hx : x < C.coordinates.x) :
    score C.toRowMountain (x+b*C.coordinates.length) (C.coordinates.x+b*C.coordinates.length) =
      min C.level (score C.mountain x C.coordinates.x) := by
  apply score_ext
  intro r
  rw [score_iff _ (Nat.ne_of_lt (Nat.add_lt_add_right hx _)), Nat.lt_min, score_iff _ (Nat.ne_of_lt hx)]
  by_cases lo : r < C.level
  · have h := term_path (x := x) (y := C.coordinates.x) C b (.inr ⟨Nat.le_refl _,lo⟩)
    rw [C.coordinates.parentCopy_bad b hc,
      C.coordinates.parentCopy_bad b (Nat.le_of_lt C.coordinates.root_lt_last)] at h
    exact ⟨fun a => ⟨lo,h.mp a⟩,fun a => h.mpr a.2⟩
  · rw [← C.root_copy_succ_eq]
    exact ⟨fun a => False.elim ((Nat.not_lt_of_ge (show C.coordinates.y ≤ x+b*C.coordinates.length
      by omega)) ((term_high C (b+1) (Nat.le_of_not_gt lo)).mp a).lt),
      fun a => False.elim (lo a.1)⟩

theorem ord_old (C : OrdinaryCopy.Context) (b : Nat) (hxy : p ≤ y) (hy : y < C.coordinates.x) :
    score C.toRowMountain (C.coordinates.parentCopy b p) (C.coordinates.parentCopy b y) =
      score C.mountain p y := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · rw [score_diag, score_diag]
    exact congrArg Nat.succ (C.height_parentCopy hy b)
  apply score_ext
  intro q
  rw [score_iff _ (Nat.ne_of_lt (RootIndexed.parentCopy_strict_mono _ _ lt)),
    score_iff _ (Nat.ne_of_lt lt)]
  change (C.row q).Ancestor _ _ ↔ _
  rw [C.ancestor_parentCopy_iff hy b]
  constructor
  · rintro ⟨v,path,e⟩
    have pv : p = v := Nat.le_antisymm
      ((C.parentCopy_le_iff b p v).mp (Nat.le_of_eq e))
      ((C.parentCopy_le_iff b v p).mp (Nat.le_of_eq e.symm))
    exact pv.symm ▸ path
  · intro path
    exact ⟨p,path,rfl⟩

variable (C : LowerCopy.Context)

theorem low_path (b : Nat) (hq : q ≤ C.floor) (hy : y ≤ C.coordinates.x) :
    (C.row q).Ancestor (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y) ↔
      (C.mountain.row q).Ancestor x y := by
  apply path_iff
  · intro p hp
    apply cut_low _ _ _ _
      (fun _ lt => C.parent_original
        (Nat.le_trans (Nat.le_of_lt_succ lt) (Nat.le_of_lt C.coordinates.root_lt_last))) _ hp
    intro n
    apply ParentForest.Refines.ancestor
      (C.toRowMountain.refines_le (show q ≤ C.floor+n*C.rise by omega))
    exact C.lifted_ancestor_copy (Nat.le_refl _) C.last_inCone
      (lower_anc_cut C (Nat.le_refl _)) (Nat.le_refl _) n
  · intro s sy ne
    have hs := Nat.le_trans sy hy
    by_cases cone : C.InCone s
    · have hcy := C.root_le_of_inCone cone
      have hlt : C.coordinates.y < s := by omega
      rw [C.coordinates.parentCopy_bad b hcy]
      change C.parent q (C.coordinates.encode s b) = _
      rcases Nat.eq_or_lt_of_le hq with rfl|l
      · rw [C.parent_encode_reference hlt hs cone b (Nat.le_refl _) (Nat.le_add_right _ _)]
        cases h : (C.mountain.row C.floor).parent s with
        | none => rfl
        | some p =>
          simp only [Option.map_some,C.coordinates.parentCopy_bad b
            (C.root_le_of_inCone (C.high_parent_inCone cone (Nat.le_refl _) h))]
      · exact C.parent_encode_low hlt hs l b
    · exact C.parent_outside_all hs cone b

/-- The b-fold update in original coordinates. -/
def raised (D : Score) (c u k i b : Nat) : Score := fun x y =>
  if Score.branch D c k i x ∧ D c c ≤ D x y then D x y + b*(D u u - D c c) else D x y

theorem block_lift (b : Nat) (hq : C.floor ≤ q) (hy : y ≤ C.coordinates.x) (cone : C.InCone y) :
    (C.row (q+b*C.rise)).Ancestor (C.coordinates.parentCopy b x)
        (C.coordinates.parentCopy b y) ↔ (C.mountain.row q).Ancestor x y := by
  rw [C.coordinates.parentCopy_bad b (C.root_le_of_inCone cone)]
  constructor
  · intro path
    obtain ⟨a,h,eq⟩ := C.lifted_ancestor_preimage hy cone hq b path
    have ha := C.root_le_of_inCone (C.high_ancestor_inCone hq cone h)
    rw [← C.coordinates.parentCopy_bad b ha] at eq
    rw [inj C.coordinates eq]
    exact h
  · intro path
    have hx := C.root_le_of_inCone (C.high_ancestor_inCone hq cone path)
    rw [C.coordinates.parentCopy_bad b hx]
    exact C.lifted_ancestor_copy hq cone path hy b

theorem block_outside (b : Nat) (hy : y ≤ C.coordinates.x) (out : ¬C.InCone y) :
    (C.row q).Ancestor (C.coordinates.parentCopy b x)
        (C.coordinates.parentCopy b y) ↔ (C.mountain.row q).Ancestor x y := by
  rcases Nat.lt_or_ge q C.floor with lt|ge
  · exact low_path C b (Nat.le_of_lt lt) hy
  constructor
  · intro path
    obtain ⟨a,h,eq⟩ := C.outside_ancestor_preimage hy out ge b path
    rw [inj C.coordinates eq]
    exact h
  · intro path
    exact C.outside_ancestor_copy ge out path hy b

theorem block_below (b : Nat) (hxy : x < y) (hy : y ≤ C.coordinates.x)
    (small : score C.mountain x y ≤ C.floor) :
    score C.toRowMountain (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y) =
      score C.mountain x y := by
  have ne := Nat.ne_of_lt (parentCopy_strict_mono C.coordinates b hxy)
  have h : ∀ r, r ≤ C.floor →
      (r < score C.toRowMountain (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y)
      ↔ r < score C.mountain x y) := by
    intro r hr
    rw [score_iff _ ne,score_iff _ (Nat.ne_of_lt hxy),C.toRowMountain_row]
    exact low_path C b hr hy
  have := h _ small
  have := h (score C.mountain x y-1) (by omega)
  omega

theorem block_raised (b : Nat) (hxy : x < y) (hy : y ≤ C.coordinates.x) (cone : C.InCone y)
    (large : C.floor < score C.mountain x y) :
    score C.toRowMountain (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y) =
      score C.mountain x y + b*C.rise := by
  have ne := Nat.ne_of_lt (parentCopy_strict_mono C.coordinates b hxy)
  have h : ∀ r, C.floor ≤ r →
      (r+b*C.rise < score C.toRowMountain (C.coordinates.parentCopy b x)
          (C.coordinates.parentCopy b y) ↔ r < score C.mountain x y) := by
    intro r hr
    rw [score_iff _ ne,score_iff _ (Nat.ne_of_lt hxy),C.toRowMountain_row]
    exact block_lift C b hr hy cone
  have := h _ (Nat.le_of_lt large)
  have := h (score C.mountain x y-1) (by omega)
  omega

theorem block_old_le (b : Nat) (hxy : x ≤ y) (hy : y ≤ C.coordinates.x) (lo : i < k) :
    score C.toRowMountain (C.coordinates.parentCopy b x) (C.coordinates.parentCopy b y) =
      raised (score C.mountain) C.coordinates.y C.coordinates.x k i b x y := by
  unfold raised
  rw [lower_delta C]
  simp only [lower_branch C lo,score_diag C.mountain C.coordinates.y]
  change _ = if C.InCone x ∧ C.floor+1 ≤ score C.mountain x y then
    score C.mountain x y+b*C.rise else score C.mountain x y
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · rw [score_diag,score_diag,C.toRowMountain_height,C.height_parentCopy hy]
    by_cases h : C.InCone x
    · rw [if_pos h, if_pos ⟨h,Nat.succ_le_succ h.1⟩]
      omega
    · rw [if_neg h, if_neg (fun a => h a.1)]
  by_cases small : score C.mountain x y ≤ C.floor
  · rw [if_neg (by omega : ¬(C.InCone x ∧ C.floor+1 ≤ score C.mountain x y))]
    exact block_below C b lt hy small
  have high : C.floor < score C.mountain x y := by omega
  have old := (score_iff C.mountain (Nat.ne_of_lt lt)).mp high
  by_cases cone : C.InCone y
  · have hx := C.high_ancestor_inCone (Nat.le_refl _) cone old
    rw [if_pos ⟨hx,high⟩]
    exact block_raised C b lt hy cone high
  · have out := C.high_ancestor_outside (Nat.le_refl _) cone old
    rw [if_neg (fun a => out a.1)]
    have h : ∀ r,
        (r < score C.toRowMountain (C.coordinates.parentCopy b x)
            (C.coordinates.parentCopy b y) ↔ r < score C.mountain x y) := by
      intro r
      rw [score_iff _ (Nat.ne_of_lt (parentCopy_strict_mono C.coordinates b lt)),
        score_iff _ (Nat.ne_of_lt lt),C.toRowMountain_row]
      exact block_outside C b hy cone
    have := h (score C.toRowMountain (C.coordinates.parentCopy b x)
      (C.coordinates.parentCopy b y))
    have := h (score C.mountain x y)
    omega

end OneY.PairPTO.Native.Blocks
