import OneY.PairPTO.NativeBlocks

/-!
# The path through an arbitrary native seam

A path from inside the bad part into a later block must traverse each
intervening block boundary. The estimate includes the rightmost seam,
even though that column will ultimately be deleted.
-/
namespace OneY.PairPTO.Native.Blocks
open Numeric RootGeometry

variable {a : RootedRow} {i c x j k b p y q r : Nat}

abbrev offset (c x b : Nat) := b * (x-c)

theorem succ_cut (cx : c < x) (b : Nat) : c+offset c x (b+1) = x+offset c x b := by
  unfold offset
  rw [Nat.succ_mul]
  omega

theorem before (h : BadAt a k j x c) : c < x :=
  (rows (layers a k).row j).forest.parent_left h.1

theorem raised_above (D : Score) (ge : k ≤ i) :
    raised D c x k i b p y = D p y := by
  simp [raised, Score.branch, Nat.not_lt_of_ge ge]

theorem ord_seam (C : OrdinaryCopy.Context) (b : Nat) (cp : C.coordinates.y ≤ p)
    (px : p < C.coordinates.x) :
    score C.toRowMountain (p+b*C.coordinates.length) (C.coordinates.x+b*C.coordinates.length) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro lt
  have path := (score_iff _ (Nat.ne_of_lt (Nat.add_lt_add_right px _))).mp lt
  have cut : C.coordinates.x+b*C.coordinates.length =
      C.coordinates.parentCopy (b+1) C.coordinates.y := by
    rw [C.coordinates.parentCopy_bad (b+1) (Nat.le_refl _)]
    exact (succ_cut C.coordinates.root_lt_last b).symm
  rw [cut] at path
  obtain ⟨v,anc,eq⟩ := (C.ancestor_parentCopy_iff C.coordinates.root_lt_last (b+1)).mp path
  rw [C.coordinates.parentCopy_good _ anc.lt] at eq
  have := anc.lt
  omega

def Fence (M : RowMountain) (c x b : Nat) : Prop :=
  ∀ {r y p}, c < y → y ≤ x → (M.row r).parent (y+offset c x b) = some p →
    p < c ∨ c+offset c x b ≤ p

theorem fence_image (Q : CopyCoordinates.Context) (b v : Nat) :
    Q.parentCopy b v < Q.y ∨ Q.y+b*Q.length ≤ Q.parentCopy b v := by
  unfold CopyCoordinates.Context.parentCopy
  split <;> omega

theorem ord_fence (C : OrdinaryCopy.Context) (b : Nat) :
    Fence C.toRowMountain C.coordinates.y C.coordinates.x b := by
  intro r y p cy yx e
  change C.parent r (C.coordinates.encode y b) = _ at e
  rcases Nat.eq_or_lt_of_le yx with rfl|lt
  · rw [show C.coordinates.encode C.coordinates.x b = C.coordinates.encode C.coordinates.y (b+1)
        from (succ_cut C.coordinates.root_lt_last b).symm,
      C.parent_encode (Nat.le_refl _) C.coordinates.root_lt_last (b+1) r] at e
    obtain ⟨v,par,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [C.coordinates.parentCopy_good _ ((C.mountain.row r).parent_left par)]
    exact .inl ((C.mountain.row r).parent_left par)
  · rw [C.parent_encode (Nat.le_of_lt cy) lt b r] at e
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fence_image _ _ _

theorem term_fence (C : TerminalCopy.Context) (b : Nat) :
    Fence C.toRowMountain C.coordinates.y C.coordinates.x b := by
  intro r y p cy yx e
  change C.parent r (C.coordinates.encode y b) = _ at e
  rw [C.parent_encode cy yx b r] at e
  split at e
  · exact .inl ((C.mountain.row r).parent_left e)
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fence_image _ _ _

theorem low_fence (C : LowerCopy.Context) (b : Nat) :
    Fence C.toRowMountain C.coordinates.y C.coordinates.x b := by
  intro r y p cy yx e
  change C.parent r (C.coordinates.encode y b) = _ at e
  rw [C.parent_encode cy yx b r] at e
  split at e
  · next h =>
    have step : ∀ {q}, C.floor ≤ q →
        ((C.mountain.row q).parent y).map (fun v => v + b*C.coordinates.length) = some p →
        C.coordinates.y+b*C.coordinates.length ≤ p := by
      intro q hq e'
      obtain ⟨v,par,rfl⟩ := Option.map_eq_some_iff.mp e'
      exact Nat.add_le_add_right
        (C.root_le_of_inCone (C.high_parent_inCone h.1 hq par)) _
    right
    split at e
    · exact step (Nat.le_refl _) e
    · exact step (by omega) e
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fence_image _ _ _

theorem fence (h : BadAt a k j x c) (i b : Nat) :
    Fence (expandedMountain a h i) c x b := by
  unfold expandedMountain
  split
  · next hi => exact low_fence (badAtLowerContext a h hi) b
  split
  · exact term_fence (badAtTerminalContext a h) b
  exact ord_fence ⟨level a i,⟨c,x,before h⟩⟩ b

theorem fence_path {M : RowMountain} (f : Fence M c x b) (cp : c ≤ p)
    (pc : p < c+offset c x b) (cy : c+offset c x b < y) (yx : y ≤ x+offset c x b)
    (path : (M.row r).Ancestor p y) : (M.row r).Ancestor (c+offset c x b) y := by
  induction path with
  | @direct y e =>
    rw [show y = (y-offset c x b)+offset c x b by omega] at e
    have := f (by omega) (by omega) e
    omega
  | @step v y path e ih =>
    have := path.lt
    have := (M.row r).parent_left e
    have e' := e
    rw [show y = (y-offset c x b)+offset c x b by omega] at e'
    have := f (by omega) (by omega) e'
    by_cases eq : v = c+offset c x b
    · exact .direct (eq ▸ e)
    exact .step (ih (by omega) (by omega)) e

theorem fence_score {M : RowMountain} (f : Fence M c x b) (cp : c ≤ p)
    (pc : p < c+offset c x b) (cy : c+offset c x b ≤ y) (yx : y ≤ x+offset c x b) :
    score M p y = min (score M p (c+offset c x b)) (score M (c+offset c x b) y) := by
  have v := score_valid M (y+1)
  rcases Nat.eq_or_lt_of_le cy with rfl|lt
  · exact (Nat.min_eq_left (Nat.le_of_lt (v.strict pc (Nat.lt_succ_self _)))).symm
  have e := v.same pc lt (Nat.lt_succ_self _)
  have le : score M p y ≤ score M (c+offset c x b) y := by
    apply Nat.le_of_not_gt
    intro g
    have path := (score_iff M (Nat.ne_of_lt (Nat.lt_trans pc lt))).mp g
    have := (score_iff M (Nat.ne_of_lt lt)).mpr (fence_path f cp pc lt yx path)
    omega
  rw [Nat.min_eq_left le] at e
  exact e.symm

theorem within (h : BadAt a k j x c) (i b : Nat) (cp : c ≤ p)
    (py : p ≤ y) (yx : y < x) :
    score (expandedMountain a h i) (p+offset c x b) (y+offset c x b) =
      raised (scores a i) c x k i b p y := by
  let Q : CopyCoordinates.Context := ⟨c,x,before h⟩
  rw [show p+offset c x b = Q.parentCopy b p from (Q.parentCopy_bad b cp).symm,
    show y+offset c x b = Q.parentCopy b y from (Q.parentCopy_bad b (Nat.le_trans cp py)).symm]
  unfold expandedMountain
  split
  · next hi => exact block_old_le (badAtLowerContext a h hi) b py (Nat.le_of_lt yx) hi
  · next hi =>
    rw [raised_above _ (Nat.le_of_not_gt hi)]
    split
    · next eq => subst i; exact term_old (badAtTerminalContext a h) b py yx
    exact ord_old ⟨level a i,Q⟩ b py yx

theorem frozen (h : BadAt a k j x c) (i b : Nat) (pc : p < c)
    (cy : c ≤ y) (yx : y < x) :
    score (expandedMountain a h i) p (y+offset c x b) = scores a i p y := by
  let Q : CopyCoordinates.Context := ⟨c,x,before h⟩
  have eq : score (expandedMountain a h i) (Q.parentCopy b p) (Q.parentCopy b y) =
      scores a i p y := by
    have py := Nat.le_of_lt (Nat.lt_of_lt_of_le pc cy)
    unfold expandedMountain
    split
    · next hi =>
      refine (block_old_le (badAtLowerContext a h hi) b py (Nat.le_of_lt yx) hi).trans ?_
      change raised (scores a i) c x k i b p y = _
      simp [raised,Score.branch,Nat.not_le_of_lt pc]
    split
    · next e => subst i; exact term_old (badAtTerminalContext a h) b py yx
    exact ord_old ⟨level a i,Q⟩ b py yx
  rw [Q.parentCopy_good b pc,Q.parentCopy_bad b cy] at eq
  exact eq

theorem first (h : BadAt a k j x c) (i : Nat) (py : p ≤ y) (yx : y < x) :
    score (expandedMountain a h i) p y = scores a i p y := by
  let Q : CopyCoordinates.Context := ⟨c,x,before h⟩
  rw [show p = Q.parentCopy 0 p from (Q.parentCopy_zero p).symm,
      show y = Q.parentCopy 0 y from (Q.parentCopy_zero y).symm]
  simp only [show ∀ z, scores a i (Q.parentCopy 0 p) (Q.parentCopy 0 z) = scores a i p z
    from fun z => by rw [Q.parentCopy_zero,Q.parentCopy_zero]]
  unfold expandedMountain
  split
  · next hi =>
    refine (block_old_le (badAtLowerContext a h hi) 0 py (Nat.le_of_lt yx) hi).trans ?_
    simp [raised]
    rfl
  split
  · next e => subst i; exact term_old (badAtTerminalContext a h) 0 py yx
  exact ord_old ⟨level a i,Q⟩ 0 py yx

theorem lower_full (h : BadAt a k j x c) (lo : i < k) :
    scores a i c x = scores a i c c := by
  let C := badAtLowerContext a h lo
  have anc := lower_anc_cut C (Nat.le_refl _)
  have le := (score_iff (level a i) (Nat.ne_of_lt (before h)) (q := (level a i).height c)).mpr anc
  unfold scores
  have := (score_valid (level a i) (x+1)).bound (before h) (Nat.lt_succ_self _)
  rw [score_diag] at this ⊢
  omega

theorem end_seam (h : BadAt a k j x c) (i b : Nat) (cp : c ≤ p) (px : p < x) :
    score (expandedMountain a h i) (p+offset c x b) (x+offset c x b) =
      min (Score.cap (raised (scores a i) c x k i b) x k j i)
        (raised (scores a i) c x k i b p x) := by
  unfold expandedMountain Score.cap
  by_cases lo : i < k
  · rw [dif_pos lo,if_pos lo]
    let C := badAtLowerContext a h lo
    have eq := block_old_le C b (Nat.le_of_lt px) (Nat.le_refl _) lo
    have eq' := block_old_le C b (Nat.le_refl x) (Nat.le_refl _) lo
    have lt := (score_valid C.toRowMountain (C.coordinates.parentCopy b x+1)).strict
      (RootIndexed.parentCopy_strict_mono _ _ px) (Nat.lt_succ_self _)
    rw [eq,eq'] at lt
    refine Eq.trans ?_ (Nat.min_eq_right (Nat.le_of_lt lt)).symm
    rw [C.coordinates.parentCopy_bad b cp,C.coordinates.parentCopy_bad b (Nat.le_of_lt (before h))] at eq
    exact eq
  rw [dif_neg lo,if_neg lo,raised_above _ (Nat.le_of_not_gt lo)]
  split
  · next e =>
    subst i
    exact term_seam (badAtTerminalContext a h) b cp px
  · rw [Nat.zero_min]
    exact ord_seam ⟨level a i,⟨c,x,before h⟩⟩ b cp px

end OneY.PairPTO.Native.Blocks
