import OneY.PairPTO.Barrier
import OneY.PairPTO.NativeLower
import OneY.PairPTO.NativeTerminal

/-! At internal endpoints u the seam is physically at x, so the right-hand
columns have a different offset from that in the abstract copy. -/
namespace OneY.PairPTO.Native
open RootGeometry Numeric
variable {a b : RootedRow} {c u x k j i p y : Nat}

theorem Payment.updated (h : Payment a b u x k j c)
    (cu : c < u) (ux : u < x) (py : p ≤ y) (yx : y < x) :
    Score.updated (scores b i) c x k i p y =
      Score.updated (scores a i) c u k i p y := by
  by_cases ik : i < k
  · have e : scores b i x x = scores a i u u := by
      rw [scores,scores,score_diag,score_diag]
      exact congrArg Nat.succ (h.tip i ik).height.symm
    have br : Score.branch (scores b i) c k i p ↔ Score.branch (scores a i) c k i p := by
      unfold Score.branch
      rw [← score_agrees h.pre (Nat.lt_trans cu ux) (x := c),
        ← score_agrees h.pre (Nat.lt_of_le_of_lt py yx) (x := c)]
    simp only [Score.updated, br, e, ← score_agrees h.pre yx (x := p),
      ← score_agrees h.pre (Nat.lt_trans cu ux) (x := c)]
  · rw [Score.updated_above (Nat.le_of_not_gt ik),Score.updated_above (Nat.le_of_not_gt ik)]
    exact (score_agrees h.pre yx i).symm

theorem Payment.left_leg (h : Payment a b u x k j c) (pu : p < u) (ux : u < x) :
    min (Score.cap (scores a i) u k j i) (scores a i p u) =
      if i < k then scores b i p x else
        if i = k then min j (scores b i p x) else 0 := by
  apply score_ext
  intro q
  have eq (hi : i < k ∨ i = k ∧ q < j) :
      q < scores a i p u ↔ q < scores b i p x := by
    rw [scores,scores,score_iff _ (Nat.ne_of_lt pu),
      score_iff _ (Nat.ne_of_lt (Nat.lt_trans pu ux))]
    rcases hi with lt | ⟨rfl,lt⟩
    · exact (h.tip i lt).anc q p
    · exact parent_ancestors (Nat.le_of_lt ux)
        ((layers_agree_below a b h.pre _).rows q).2 (h.below q lt) p
  unfold Score.cap
  by_cases ik : i < k
  · have ub : scores a i p u < scores a i u u :=
      (score_valid (level a i) (u+1)).strict pu (Nat.lt_succ_self _)
    rw [if_pos ik,if_pos ik,Nat.min_eq_right (Nat.le_of_lt ub)]
    exact eq (.inl ik)
  rw [if_neg ik,if_neg ik]
  by_cases e : i = k
  · rw [if_pos e,if_pos e]
    by_cases lt : q < j
    · have := eq (.inr ⟨e,lt⟩); omega
    · omega
  rw [if_neg e,if_neg e]
  omega

theorem Payment.old (h : Payment a b u x k j c)
    (cu : c < u) (ux : u < x) (py : p ≤ y) (yx : y < x) :
    score (expandedMountain b h.bad i) (Price.old c x p) (Price.old c x y) =
      Score.updated (scores a i) c u k i p y := by
  rw [← h.updated cu ux py yx]
  unfold expandedMountain
  split
  · next lo =>
    let C := badAtLowerContext b h.bad lo
    have e := lower_old C py yx lo
    rw [shift_one,shift_one] at e
    exact e
  · next hi =>
    rw [Score.updated_above (Nat.le_of_not_gt hi)]
    split
    · next eq =>
      subst i
      have e := terminal_old (badAtTerminalContext b h.bad) py yx
      rw [shift_one, shift_one] at e
      exact e
    · let C : OrdinaryCopy.Context := ⟨level b i,⟨c,x,Nat.lt_trans cu ux⟩⟩
      have e := ordinary_old C py yx
      rw [shift_one, shift_one] at e
      exact e

theorem Payment.cross (h : Payment a b u x k j c)
    (cp : c ≤ p) (pu : p < u) (ux : u < x) (cy : c ≤ y) (yx : y < x) :
    score (expandedMountain b h.bad i) p (Price.old c x y) =
      Score.seam (scores a i) c u k j i p y := by
  have cu := Nat.lt_of_le_of_lt cp pu
  have cx := Nat.lt_trans cu ux
  have px := Nat.lt_trans pu ux
  have from_x : x ≤ Price.old c x y := by rw [Price.old_of_ge cy]; omega
  have bound : Price.old c x y < x+(x-c) := by rw [Price.old_of_ge cy]; omega
  unfold Score.seam
  rw [h.left_leg pu ux, ← h.old cu ux cy yx, Price.old_cut cx]
  unfold expandedMountain
  by_cases ik : i < k
  · rw [dif_pos ik, if_pos ik]
    let C := badAtLowerContext b h.bad ik
    rw [barrier_score (lower_barrier C) cp px from_x bound,
      lower_prefix C (Nat.le_refl _)]
    rfl
  rw [dif_neg ik, if_neg ik]
  by_cases e : i = k
  · subst i
    rw [if_pos rfl,if_pos rfl]
    let C := badAtTerminalContext b h.bad
    have q := terminal_seam C cp px
    rw [shift_one,Price.old_cut C.coordinates.root_lt_last] at q
    exact (barrier_score (terminal_barrier C) cp px from_x bound).trans
      (congrArg (fun v => min v (score C.toRowMountain x (Price.old c x y))) q)
  · rw [if_neg e,if_neg e,Nat.zero_min]
    let C : OrdinaryCopy.Context := ⟨level b i,⟨c,x,cx⟩⟩
    have q := ordinary_cross C cp px cy yx
    rw [shift_one] at q
    exact q

end OneY.PairPTO.Native
