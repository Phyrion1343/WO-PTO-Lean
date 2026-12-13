import OneY.PairPTO.Endpoint
import OneY.PairPTO.Scale
import OneY.OrdinaryCopySelection

/-! A crossing path must visit the first column of the final copy. -/
namespace OneY.PairPTO.Native
open RootGeometry Numeric

variable {a b : RootedRow} {c u x k j i p y z l : Nat}

theorem score_ext {m n : Nat} (h : ∀ q, q < m ↔ q < n) : m = n := by
  have := h m
  have := h n
  omega

theorem ordinary_old (C : OrdinaryCopy.Context) (hxy : p ≤ y) (hy : y < C.coordinates.x) :
    score C.toRowMountain (C.coordinates.parentCopy 1 p) (C.coordinates.parentCopy 1 y) =
      score C.mountain p y := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · rw [score_diag, score_diag]
    exact congrArg Nat.succ (C.height_parentCopy hy 1)
  apply score_ext
  intro q
  rw [score_iff _ (Nat.ne_of_lt (RootIndexed.parentCopy_strict_mono _ _ lt)),
    score_iff _ (Nat.ne_of_lt lt)]
  change (C.row q).Ancestor _ _ ↔ _
  rw [C.ancestor_parentCopy_iff hy 1]
  constructor
  · rintro ⟨v,path,e⟩
    have pv : p = v := Nat.le_antisymm
      ((C.parentCopy_le_iff 1 p v).mp (Nat.le_of_eq e))
      ((C.parentCopy_le_iff 1 v p).mp (Nat.le_of_eq e.symm))
    exact pv.symm ▸ path
  · intro path
    exact ⟨p,path,rfl⟩

theorem shift_one (Q : CopyCoordinates.Context) (p : Nat) :
    Q.parentCopy 1 p = Price.old Q.y Q.x p := by
  simp [CopyCoordinates.Context.parentCopy,CopyCoordinates.Context.length,Price.old]

theorem ordinary_cross (C : OrdinaryCopy.Context)
    (hp : C.coordinates.y ≤ p) (hpx : p < C.coordinates.x)
    (hy : C.coordinates.y ≤ y) (hyx : y < C.coordinates.x) :
    score C.toRowMountain p (C.coordinates.parentCopy 1 y) = 0 := by
  have lt : p < C.coordinates.parentCopy 1 y := by
    rw [shift_one, Price.old_of_ge hy]
    omega
  apply Classical.byContradiction
  intro h
  have anc := (score_iff C.toRowMountain (Nat.ne_of_lt lt) (q := 0)).mp
    (Nat.pos_of_ne_zero h)
  obtain ⟨q,_,eq⟩ := (C.ancestor_parentCopy_iff hyx 1).mp anc
  rw [shift_one] at eq
  unfold Price.old at eq
  split at eq <;> omega

def Barrier (M : RowMountain) (c x : Nat) : Prop :=
  ∀ {r y p}, x < y → y < x+(x-c) → (M.row r).parent y = some p →
    p < c ∨ x ≤ p

theorem barrier_path {M : RowMountain} (h : Barrier M c x) (hp : c ≤ p)
    (hpx : p < x) (hy : x < y) (bound : y < x+(x-c))
    (path : (M.row i).Ancestor p y) : (M.row i).Ancestor x y := by
  induction path with
  | direct e => have := h hy bound e; omega
  | @step v y path e ih =>
    have := h hy bound e
    have := path.lt
    have := (M.row i).parent_left e
    by_cases eq : v = x
    · exact .direct (eq ▸ e)
    exact .step (ih (by omega) (by omega)) e

theorem barrier_score {M : RowMountain} (h : Barrier M c x)
    (hp : c ≤ p) (hpx : p < x) (hy : x ≤ y) (b : y < x+(x-c)) :
    score M p y = min (score M p x) (score M x y) := by
  have v := score_valid M (y+1)
  rcases Nat.eq_or_lt_of_le hy with rfl | lt
  · exact (Nat.min_eq_left (Nat.le_of_lt (v.strict hpx (Nat.lt_succ_self _)))).symm
  have e := v.same hpx lt (Nat.lt_succ_self _)
  have le : score M p y ≤ score M x y := by
    apply Classical.byContradiction
    intro g
    have path := (score_iff M (Nat.ne_of_lt (Nat.lt_trans hpx lt))).mp
      (Nat.lt_of_not_ge g)
    have := (score_iff M (Nat.ne_of_lt lt)).mpr (barrier_path h hp hpx lt b path)
    omega
  rw [Nat.min_eq_left le] at e
  exact e.symm

private theorem split_image (Q : CopyCoordinates.Context) (t : Nat) :
    Q.parentCopy 1 t < Q.y ∨ Q.x ≤ Q.parentCopy 1 t := by
  rw [shift_one]
  unfold Price.old
  split <;> omega

private theorem source_index (Q : CopyCoordinates.Context) (hy : Q.x < y)
    (bound : y < Q.x+(Q.x-Q.y)) :
    ∃ t, Q.y < t ∧ t < Q.x ∧ y = Q.encode t 1 := by
  have := Q.root_lt_last
  refine ⟨y-Q.length,?_,?_,?_⟩ <;>
    simp only [CopyCoordinates.Context.encode, CopyCoordinates.Context.length, Nat.one_mul] <;> omega

theorem terminal_barrier (C : TerminalCopy.Context) :
    Barrier C.toRowMountain C.coordinates.y C.coordinates.x := by
  intro r y p hy b e
  obtain ⟨t,ct,tx,rfl⟩ := source_index _ hy b
  change C.parent r _ = _ at e
  rw [C.parent_encode ct (Nat.le_of_lt tx) 1 r, if_neg (by intros h; exact Nat.ne_of_lt tx h.1)] at e
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
  exact split_image _ _

theorem lower_barrier (C : LowerCopy.Context) :
    Barrier C.toRowMountain C.coordinates.y C.coordinates.x := by
  intro r y p hy b e
  obtain ⟨t,ct,tx,rfl⟩ := source_index _ hy b
  change C.parent r _ = _ at e
  rw [C.parent_encode ct (Nat.le_of_lt tx) 1 r] at e
  split at e
  · next h =>
    have step : ∀ {q}, C.floor ≤ q →
        ((C.mountain.row q).parent t).map (fun v => v + 1*C.coordinates.length) = some p →
        C.coordinates.x ≤ p := by
      intro q hq e'
      obtain ⟨v,par,rfl⟩ := Option.map_eq_some_iff.mp e'
      have := C.root_le_of_inCone (C.high_parent_inCone h.1 hq par)
      have := C.coordinates.root_add_length
      rw [Nat.one_mul]
      omega
    right
    split at e
    · exact step (Nat.le_refl _) e
    · exact step (by omega) e
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact split_image _ _

end OneY.PairPTO.Native
