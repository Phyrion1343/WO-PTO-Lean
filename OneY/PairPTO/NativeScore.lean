import OneY.PairPTO.Score
import OneY.TopForestGeometry
import OneY.Extraction

/-!
# Reading geometric scores from the actual 1-Y forests

Rows are numbered from zero. A score of zero is the empty score, and
row `q` is present exactly when the score exceeds `q`. Off the diagonal
the row test is strict ancestry, computed from the original parent map.
The same-target law uses comparability in a *single* row forest. For
different extraction layers we use the computed top forest.
-/

namespace OneY.PairPTO.Native

open RootGeometry Numeric YesMetaZFC.BMS

variable {x y z q i k : Nat} (M : RowMountain)

/-- Scan rows strictly below the given bound from the top down. -/
def scan (x y : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    if (ancestorChain (M.row r).parent y y).contains x then r + 1 else scan x y r

theorem scan_spec (n : Nat) :
    q < scan M x y n ↔ q < n ∧ (M.row q).Ancestor x y := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    split
    · next h =>
      have a := ParentForest.ancestor_of_zeroY
        ((ZeroY.Forest.ancestorChain_contains_iff (M.row n).parent_left).mp h)
      exact ⟨fun t => ⟨t, ParentForest.Refines.ancestor
        (M.refines_le (by omega : q ≤ n)) a⟩, And.left⟩
    · next h =>
      rw [ih]
      refine ⟨fun ⟨b, a⟩ => ⟨by omega, a⟩, fun ⟨b, a⟩ => ⟨?_, a⟩⟩
      by_cases e : q = n
      · subst q
        exact False.elim (h ((ZeroY.Forest.ancestorChain_contains_iff
          (M.row n).parent_left).mpr (ParentForest.ancestor_to_zeroY a)))
      · omega

theorem ancestor_bounds (a : (M.row q).Ancestor x y) :
    q ≤ M.height x ∧ q < M.height y := by
  induction a with
  | direct h => exact ⟨M.parent_endpoint h, M.parent_source h⟩
  | step _ h ih => exact ⟨ih.1, M.parent_source h⟩

def score : Score := fun x y =>
  if x = y then M.height x + 1 else scan M x y (M.height y)

@[simp] theorem score_diag (x : Nat) : score M x x = M.height x + 1 := by
  simp [score]

theorem score_iff (h : x ≠ y) : q < score M x y ↔ (M.row q).Ancestor x y := by
  rw [score, if_neg h, scan_spec]
  exact ⟨And.right, fun a => ⟨(ancestor_bounds M a).2, a⟩⟩

private theorem ext_rows {a b : Nat} (h : ∀ q, q < a ↔ q < b) : a = b := by
  have := h a
  have := h b
  omega

theorem score_valid (n : Nat) : Score.Valid (score M) n where
  diag := by intros; rw [score_diag]; omega
  bound := by
    intro x y xy _
    rw [score_diag]
    apply Nat.le_of_not_gt
    intro h
    have := (ancestor_bounds M ((score_iff M (Nat.ne_of_lt xy)).mp h)).1
    omega
  strict := by
    intro x y xy _
    rw [score_diag]
    by_cases h : M.height y < score M x y
    · have := (ancestor_bounds M ((score_iff M (Nat.ne_of_lt xy)).mp h)).2
      omega
    · omega
  same := by
    intro x y z xy yz _
    apply ext_rows
    intro q
    rw [Nat.lt_min, Nat.lt_min, score_iff M (Nat.ne_of_lt xy),
      score_iff M (Nat.ne_of_lt yz), score_iff M (Nat.ne_of_lt (Nat.lt_trans xy yz))]
    refine ⟨fun ⟨a, b⟩ => ⟨a.trans b, b⟩, fun ⟨a, b⟩ => ⟨?_, b⟩⟩
    exact ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
      (M.row q).parent_left (ParentForest.ancestor_to_zeroY a)
      (ParentForest.ancestor_to_zeroY b) xy)

/-- Full score is exactly physical reachability of the column top,
including the zero-length path to one's own top. -/
theorem full_iff (x y : Nat) :
    score M x y = score M x x ↔ Geometry.Reach M.toMountain x (M.height y) y := by
  rw [M.vertex_iff]
  by_cases h : x = y
  · subst y
    exact ⟨fun _ => ⟨Nat.le_refl _, M.top_root _⟩, fun _ => rfl⟩
  rw [score_diag, M.rootAt_eq_iff_path (r := M.height x) rfl, or_iff_left h]
  constructor
  · intro e
    have a := (score_iff M h (q := M.height x)).mp (by omega)
    exact ⟨Nat.le_of_lt (ancestor_bounds M a).2, a⟩
  · rintro ⟨_, a⟩
    have lo := (score_iff M h).mpr a
    have hi := (score_valid M (y+1)).bound a.lt (Nat.lt_succ_self _)
    rw [score_diag] at hi
    omega

theorem cell_iff :
    Geometry.Reach M.toMountain x q y ↔
      M.height x ≤ q ∧ q ≤ M.height y ∧ score M x y = score M x x := by
  rw [full_iff, M.vertex_iff]
  constructor
  · exact Geometry.reach_in_cone M.toMountain
  · rintro ⟨b, v, h⟩
    exact Geometry.descend M.toMountain ((M.vertex_iff x y).mpr h) b v

/-- The physical point serving row q, with its true height. -/
theorem row_root (hq : q ≤ M.height y) :
    M.height (M.rootAt q y) = q ∧
      score M (M.rootAt q y) y = score M (M.rootAt q y) (M.rootAt q y) := by
  refine ⟨M.root_height hq, ?_⟩
  rw [full_iff, M.vertex_iff, M.root_height hq]
  exact ⟨hq, rfl⟩

def level (a : RootedRow) (i : Nat) : RowMountain :=
  mountain (layers a i).row (layers a i).positive

def scores (a : RootedRow) : Scores := fun i => score (level a i)

variable (a : RootedRow)

/-- Dropping an extraction layer takes any positive strict score to
a full score. No unconstrained search by numeric top values is used. -/
theorem lower_one (xy : x < y) (pos : 0 < scores a (i+1) x y) :
    scores a i x y = scores a i x x := by
  have anc := (score_iff (level a (i+1)) (Nat.ne_of_lt xy)).mp pos
  apply (full_iff (level a i) x y).mpr
  exact rawExtract_ancestor_vertex (layers a i).row (layers a i).positive anc

theorem lower (ik : i < k) (xy : x < y) (pos : 0 < scores a k x y) :
    scores a i x y = scores a i x x := by
  induction k with
  | zero => omega
  | succ k ih =>
    have e := lower_one a xy pos
    rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl | lt
    · exact e
    · apply ih lt
      rw [e]
      exact (score_valid (level a k) (x+1)).diag (Nat.lt_succ_self _)

theorem scores_valid (s n : Nat) : Scores.Valid (scores a) s n where
  layer := fun _ => score_valid _ _
  lower := fun ik _ xy _ => lower a ik xy

end OneY.PairPTO.Native
