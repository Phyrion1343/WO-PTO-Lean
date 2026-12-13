import OneY.PairPTO.Score

/-!
# Converting marked descent to a genuine geometric round

Reserve the last column `z` as a sentinel. The current marker `c` has
full supply to `z`. To descend to an earlier semantic column `Y`, pay
from `c` to `z` at layer zero, row zero. The prefix strictly before the
old cut is now exactly the original table without its sentinel. Keep
the old cut as the next sentinel and delete everything after it.

The extra column makes it possible to delete a nonempty suffix without
losing any ordinary columns. This avoids any assumption about the
well-order of the limit of an infinite sequence of preparations.
-/

namespace OneY.PairPTO.Scores

open Price (old old_cut old_of_ge old_of_lt)

variable {D E F : Scores} {s n m l z c Y : Nat} {e : Nat → Nat}

theorem Valid.trim (h : Valid D s n) (hm : m ≤ n) : Valid D s m where
  layer := by
    intro i hi
    have v := h.layer hi
    exact ⟨fun hx => v.diag (Nat.lt_of_lt_of_le hx hm),
      fun hxy hy => v.bound hxy (Nat.lt_of_lt_of_le hy hm),
      fun hxy hy => v.strict hxy (Nat.lt_of_lt_of_le hy hm),
      fun hxy hyz hz => v.same hxy hyz (Nat.lt_of_lt_of_le hz hm)⟩
  lower := fun hil hl hxy hy => h.lower hil hl hxy (Nat.lt_of_lt_of_le hy hm)

/-- The last old point remains last even when used as a right endpoint. -/
theorem Prepare.last (h : Prepare s n D m E e) (_hn : 0 < n) :
    e (n - 1) = m - 1 := by
  induction h with
  | refl => rfl
  | @step m E e c u k j _ hcu hu _ _ ih =>
    simp only [Function.comp_apply, ih, old_of_ge (by omega : c ≤ m - 1)]
    omega

theorem Prepare.pos (h : Prepare s n D m E e) (hn : 0 < n) : 0 < m := by
  cases h with
  | refl => exact hn
  | step _ _ _ _ _ => omega

/-- A script which ignores the last point can be run with it appended.
We keep the entire score function including all incoming sentinel scores. -/
theorem Prepare.appendLast (h : Prepare s n D m E e) :
    Prepare s (n+1) D (m+1) E e := by
  induction h with
  | refl => exact .refl
  | @step m E e c u k j _ hcu hu hk pay ih =>
    rw [show m + (u-c) + 1 = m + 1 + (u-c) by omega]
    exact .step ih hcu (by omega) hk pay

theorem Round.valid (h : Round s n D m E) (v : Valid D s n) : Valid E s m := by
  obtain ⟨l, F, f, p, ml, rfl⟩ := h
  exact (p.valid v).trim (Nat.le_of_lt ml)

theorem Prepare.before_round (h : Prepare s n D m E e) (q : Round s m E l F) :
    Round s n D l F := by
  obtain ⟨k, G, g, p, lk, rfl⟩ := q
  exact ⟨k, _, g ∘ e, h.trans p, lk, rfl⟩

/-- A single additional payment and nonempty truncation. All scores,
including all old diagonal heights, on the first `z` columns are exact. -/
theorem Valid.reset (h : Valid D s (z+1)) (hs : 0 < s) (hc : c < z) (hy : Y < c)
    (f : Score.Full (D 0) (z+1) Y c) (g : Score.Full (D 0) (z+1) c z) :
    ∃ E, Round s (z+1) D (z+1) E ∧ (∀ i x y, y < z → E i x y = D i x y) ∧
      Score.Full (E 0) (z+1) Y z := by
  have pay : 0 + 1 ≤ D 0 c z := by
    rw [g.score]
    exact (h.layer hs).diag (by omega)
  have p := Prepare.one hc (Nat.lt_succ_self z) hs pay
  refine ⟨Scores.copy D c z 0 0, ⟨_, _, _, p, by omega, rfl⟩,
    fun _ _ _ hyz => Score.copy_internal hyz, by omega, Nat.lt_succ_self z, ?_⟩
  have kept := f.copy_old (k := 0) (j := 0) (i := 0) hc
  rw [old_of_lt hy, old_cut hc] at kept
  exact kept.score

end OneY.PairPTO.Scores
