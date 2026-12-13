import OneY.PairPTO.LowerLast
import OneY.PairPTO.Scale

/-!
# The power sequence obtained by one actual seed expansion

The seed notation in the library is shifted by one. For s layers
`ZeroY.Expr.seed (s+1)` is the word (1,s+2). Its active layer is s.
All lower layers have a one-column block, floor zero and rise one.
-/

namespace OneY.PairPTO.Native

open Numeric RootGeometry

def power (s N : Nat) : ZeroY.Expr := expand (ZeroY.Expr.seed (s + 1)) N

variable {s N i r x y : Nat}

private theorem at_one (a : RootedRow) (h : 1 < a.row.value 1) :
    a.row.forest.parent 1 = some 0 ∧ height a.row 1 = 1 ∧
      a.extract.row.value 1 + 1 = a.row.value 1 := by
  have zero : a.row.value 0 = 1 := by
    apply a.rootsOne
    cases hp : a.row.forest.parent 0 with
    | none => rfl
    | some p => have := a.row.forest.parent_left hp; omega
  have one : a.row.forest.parent 1 = some 0 := by
    cases hp : a.row.forest.parent 1 with
    | none => have := a.rootsOne _ hp; omega
    | some p =>
      have := a.row.forest.parent_left hp
      rw [show p = 0 by omega]
  have ht : height a.row 1 = 1 := by
    have lo := (parent_exists_iff_lt_height _ (a.positive 1) 0).mp ⟨0, one⟩
    by_cases hi : 1 < height a.row 1
    · obtain ⟨p, hp⟩ := (parent_exists_iff_lt_height _ (a.positive 1) 1).mpr hi
      have lt := (rows a.row 1).forest.parent_left hp
      have le := parent_endpoint _ a.positive hp
      have z : height a.row 0 = 0 := TowerReconstruction.height_zero (mountain a.row a.positive)
      rw [show p = 0 by omega, z] at le
      omega
    · omega
  refine ⟨one, ht, ?_⟩
  change (rows a.row (height a.row 1)).value 1 + 1 = a.row.value 1
  rw [ht]
  change a.row.difference 1 + 1 = a.row.value 1
  simp only [Row.difference, one, zero]
  omega

theorem seed_layer (hi : i ≤ s) :
    (layers (word (ZeroY.Expr.seed (s+1))) i).row.value 1 + i = s + 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih (by omega)
    have dec := (at_one (layers (word (ZeroY.Expr.seed (s+1))) i) (by omega)).2.2
    rw [layers]
    omega

theorem seed_bad (s : Nat) : BadAt (word (ZeroY.Expr.seed (s+1))) s 0 1 0 := by
  let a := layers (word (ZeroY.Expr.seed (s+1))) s
  have endval : a.row.value 1 = 2 := by
    have h : a.row.value 1 + s = s + 2 := seed_layer (Nat.le_refl s)
    omega
  have zero : a.row.value 0 = 1 := by
    apply a.rootsOne
    cases hp : a.row.forest.parent 0 with
    | none => rfl
    | some p => have := a.row.forest.parent_left hp; omega
  exact ⟨(at_one a (by omega)).1, show a.row.value 1 = a.row.value 0 + 1 by omega⟩

theorem seed_root (s : Nat) :
    findBadRoot (ZeroY.Expr.seed (s + 1)).values (ZeroY.Expr.seed (s + 1)).legal
      ((ZeroY.Expr.seed (s + 1)).values.length - 1) = some ⟨s, 0, 0⟩ := by
  let a := ZeroY.Expr.seed (s + 1)
  change findBadRoot a.values a.legal 1 = some _
  cases hz : findBadRoot a.values a.legal 1 with
  | none =>
    have e := (word a).rootsOne 1 ((findBadRoot_none_iff _ _ _).mp hz)
    change s + 1 + 1 = 1 at e
    omega
  | some z =>
    exact congrArg some (rootAddress_unique (w := ⟨s,0,0⟩)
      (findBadRoot_sound _ _ _ hz).2 (seed_bad s))

theorem power_length (s N : Nat) : (power s N).values.length = N + 1 := by
  let a := ZeroY.Expr.seed (s + 1)
  change (expandValues a.values a.legal N).length = N + 1
  rw [expandValues_of_badRoot _ _ _ (seed_root s), reconstructedValues_length]
  change 1 + N * 1 = N + 1
  omega

private theorem single_lower (C : LowerCopy.Context) (hy : C.coordinates.y = 0)
    (hx : C.coordinates.x = 1) (hr : C.rise = 1)
    (hp : (C.mountain.row 0).parent 1 = some 0) :
    (∀ x, C.height x = x) ∧
      (∀ x r, r ≤ x → C.parent r (x+1) = some x) := by
  have hf : C.floor = 0 := by
    unfold LowerCopy.Context.floor
    rw [hy, TowerReconstruction.height_zero]
  have len : C.coordinates.length = 1 := by rw [CopyCoordinates.Context.length, hy, hx]
  constructor
  · intro x
    have e := C.height_root_copy x
    simpa only [hy, len, hf, hr, Nat.mul_one, Nat.zero_add] using e
  · intro x r le
    have h := C.parent_encode C.coordinates.root_lt_last (Nat.le_refl _) x r
    rw [if_pos ⟨C.last_inCone, by omega⟩] at h
    have e : C.coordinates.encode C.coordinates.x x = x + 1 := by
      rw [CopyCoordinates.Context.encode, hx, len]
      omega
    rw [e, hx, len, hr, hf, Nat.mul_one, Nat.zero_add, Nat.sub_eq_zero_of_le le, hp] at h
    simpa using h

private theorem seed_expanded (hi : i < s) :
    let M := expandedMountain (word (ZeroY.Expr.seed (s+1))) (seed_bad s) i
    (∀ x, M.height x = x) ∧
    (∀ x r, r ≤ x → (M.row r).parent (x+1) = some x) := by
  simp only [expandedMountain, dif_pos hi]
  let a := layers (word (ZeroY.Expr.seed (s+1))) i
  have val : a.row.value 1 + i = s + 2 := seed_layer (Nat.le_of_lt hi)
  have pair := at_one a (by omega)
  exact single_lower (badAtLowerContext _ (seed_bad s) hi) rfl rfl (by
    change height a.row 1 - height a.row 0 = 1
    have zero : height a.row 0 = 0 := TowerReconstruction.height_zero (mountain a.row a.positive)
    rw [pair.2.1, zero]) pair.1

theorem power_height (hi : i < s) (hx : x ≤ N) :
    (level (word (power s N)) i).height x = x := by
  have len : x < (power s N).values.length := by rw [power_length]; omega
  exact (expandValues_height_of_badRoot _ _ N (seed_root s) i len).trans
    ((seed_expanded hi).1 x)

theorem power_parent (hi : i < s) (hx : x < N) (hr : r ≤ x) :
    ((level (word (power s N)) i).row r).parent (x+1) = some x := by
  have len : x+1 < (power s N).values.length := by rw [power_length]; omega
  exact (expandValues_parent_of_badRoot _ _ N (seed_root s) i r len).trans
    ((seed_expanded hi).2 x r hr)

theorem power_ancestor (hi : i < s) (hy : y ≤ N) (hxy : x < y) (hr : r ≤ x) :
    ((level (word (power s N)) i).row r).Ancestor x y := by
  induction y with
  | zero => omega
  | succ y ih =>
    have hp := power_parent hi (by omega : y < N) (by omega : r ≤ y)
    rcases Nat.eq_or_lt_of_le (show x ≤ y by omega) with rfl | lt
    · exact .direct hp
    · exact .step (ih (by omega) lt) hp

theorem power_score (hi : i < s) (hxy : x ≤ y) (hy : y ≤ N) :
    scores (word (power s N)) i x y = x + 1 := by
  let M := level (word (power s N)) i
  have diag : score M x x = x + 1 := by
    rw [score_diag, power_height hi (Nat.le_trans hxy hy)]
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · exact diag
  · have anc := power_ancestor hi hy lt (Nat.le_refl x)
    have low := (score_iff M (Nat.ne_of_lt lt)).mpr anc
    have high := (score_valid M (N+1)).bound lt (by omega)
    change score M x y = _
    omega

structure Live (s B n : Nat) (D : Scores) (f : Nat → Nat) (t : ZeroY.Expr) : Prop where
  scale : Scale.Models B s n D (scores (word t)) f
  inside : ∀ {i}, i < n → f i + 1 < t.values.length - 1
  follower : ∀ {i}, i < n → (word t).row.forest.parent (f i + 1) = some (f i)
  height : ∀ {i}, i < n → 2 ≤ Numeric.height (word t).row (f i + 1)
  active : ∀ {i}, i < n → (word t).row.forest.Ancestor (f i + 1) (t.values.length - 1)
  separated : ∀ {i j}, i < j → j < n → f i + 1 < f j

structure Port (s B n : Nat) (D : Scores) (f : Nat → Nat) (t : ZeroY.Expr) : Prop
    extends Live s B n D f t where
  positive : 1 < t.values.length
  parent : (word t).row.forest.parent (t.values.length - 1) = some (t.values.length - 2)
  diff : (word t).row.value (t.values.length - 1) = (word t).row.value (t.values.length - 2) + 2
  reserve : ∀ {i}, i < n → f i + 1 < t.values.length - 2

structure Fuel (s B n : Nat) (D : Scores) (f : Nat → Nat) (t : ZeroY.Expr) (l : Nat) : Prop
    extends Live s B n D f t where
  tail : ∃ g : Nat → Nat, g l = t.values.length - 1 ∧ (∀ {i}, i < n → f i + 1 < g 0) ∧
    ∀ {i}, i < l → (word t).row.forest.Ancestor (g i) (g (i+1))

theorem power_models {n B : Nat} (len : B + 2 * n ≤ N) :
    Scale.Models B s n Scores.initial (scores (word (power s N))) (fun x => B + 2 * x) := by
  apply Scale.initial_of_eq
  intro i x y hi hxy hy
  exact power_score hi (by omega) (by omega)

end OneY.PairPTO.Native
