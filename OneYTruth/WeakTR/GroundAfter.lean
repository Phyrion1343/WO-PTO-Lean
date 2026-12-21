import OneYTruth.WeakTR.GroundLift

/-! Closure under ground lifting, including all children of a discarded ground terminal. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Ground.low_shape (d : Ground s) (t : BaseCap s a (last s))
    (h : Hit s 1 0 a) (N : ℕ) : Shape (expand s N) := by
  have len : last s < s.values.length := by have := lt_last t.lt; omega
  have u := frozen s N
  constructor
  · intro x v
    obtain ⟨b,y,k,j,rfl⟩ := old_column h v
    rcases lt_trichotomy y a with e|rfl|e
    · rw [show column h b y = y from (OneY.WeakTR.cut h).parentCopy_good b e]
      rcases d.tip _ (j.trans len) with q|⟨p,q⟩
      · exact .inl ((u.topValue j).symm.trans q)
      right
      refine ⟨p,q.copy (carry_fixed u) j ?_⟩
      intro z g
      have w : anc s 0 p y := .direct g.bottom
      exact ⟨(u.height (w.lt.trans j)).symm.trans z,g.keep u j⟩
    · exact .inl (Low.head h t k).2
    obtain ⟨w,z⟩ := Low.head h t k
    refine .inr ⟨_,z,_,?_,.inl rfl⟩
    rw [w]
    exact Low.child h t (d.flat _ _ len t _ e j) j k
  intro i x y r v e
  obtain ⟨b,z,k,j,rfl⟩ := old_column h v
  by_cases g : column h b z < last s
  · have q := ((u.rows i).2 _ g).trans e
    have l : anc s i y (column h b z) := .direct q
    exact (u.topValue (l.lt.trans g)).symm.trans (d.target _ _ _ r (g.trans len) q)
  have iz := (floor_le (show anc (expand s N) i y (column h b z) from .direct e)).2
  rcases lt_trichotomy z a with q|rfl|q
  · exact (g (((OneY.WeakTR.cut h).parentCopy_good b q).trans_lt j)).elim
  · cases b with
    | zero => exact (g (((OneY.WeakTR.cut h).parentCopy_zero _).trans_lt j)).elim
    | succ b =>
      rw [(Low.head h t k).1] at iz
      have q' := Option.some.inj (e.symm.trans ((Low.seam h t k).inner i r iz))
      rw [q']
      exact (Low.head h t (Nat.le_of_succ_le k)).2
  have l := Low.child h t (d.flat _ _ len t _ q j) j k
  rw [show ht (expand s N) (column h b z) = b+1 from l.ht] at iz
  rw [Option.some.inj (e.symm.trans (l.inner _ r iz))]
  exact (Low.head h t k).2

theorem Ground.low (d : Ground s) (t : BaseCap s a (last s))
    (h : Hit s 1 0 a) (N : ℕ) : Ground (expand s N) := by
  apply (d.low_shape t h N).make
  intro c x l w
  have len : last s < s.values.length := by have := lt_last t.lt; omega
  have v : x < last s := by
    obtain ⟨b,z,k,j,rfl⟩ := old_column h l
    rcases lt_trichotomy z a with q|rfl|q
    · exact ((OneY.WeakTR.cut h).parentCopy_good _ q).trans_lt j
    · have e := (Low.head h t k).2
      have := w.tip
      omega
    have g : ht (expand s N) (column h b z) = b+1 :=
      (Low.child h t (d.flat _ _ len t _ q j) j k).ht
    have := w.ht
    obtain rfl : b = 0 := by omega
    exact ((OneY.WeakTR.cut h).parentCopy_zero _).trans_lt j
  rcases lt_trichotomy x a with q|rfl|q
  · exact d.fixed_point (frozen s N) (.direct t.chip.bottom) q w
  · have eq := ((frozen s N).height v).symm.trans t.zero
    exact ((by decide : (1:ℕ) ≠ 0) (w.ht.symm.trans eq)).elim
  have z := d.flat _ _ len t _ q v
  have eq := w.unique (z.keep (frozen s N) v)
  subst c
  refine ⟨fun _ i j => (d.flat _ _ len t _ i (j.trans v)).keep (frozen s N) (j.trans v),?_⟩
  intro y k p
  by_cases f : y < last s
  · exact d.child _ _ z _ (f.trans len) ((keep_anc (frozen s N) f).mpr p)
  have u : anc (expand s N) 0 x (last s) := by
    rcases (le_of_not_gt f).eq_or_lt with rfl|r
    · exact p
    exact between p v r
  have n : 0 < N := by
    have i : y < last s + N*(last s-a) := (h.width N) ▸ k
    by_contra! w
    rw [Nat.eq_zero_of_le_zero w,Nat.zero_mul] at i
    omega
  have m := (Low.seam h t n).bottom
  have r : column h 1 a = last s := by
    have := t.lt
    unfold column
    rw [(OneY.WeakTR.cut h).parentCopy_bad _ (le_refl a)]
    change a + 1*(last s-a) = last s
    omega
  rw [r,show column h 0 a = a from (OneY.WeakTR.cut h).parentCopy_zero _] at m
  exact (no_through m q u).elim

#print axioms Ground.low

end Seed

end OneY.WeakTR
