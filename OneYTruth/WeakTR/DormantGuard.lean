import OneYTruth.WeakTR.DormantFence

/-! A guarded block has no outside descendants. Move the first outside column, including the case when it is a seam. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

structure GuardedBlock (s : ZeroY.Expr) (a n : ℕ) : Prop extends Dormant s a n where
  fence : a+n*3+1 < s.values.length → Sealed s a n

theorem Dormant.guarded (d : Dormant s a n) (l : m < n) :
    GuardedBlock s a m :=
  ⟨d.shorten l.le,fun _ => d.sealed_earlier l⟩

theorem GuardedBlock.untouched (d : GuardedBlock s a n)
    (p : anc s i x y) (k : a+n*3 < y) (l : y < s.values.length) :
    x ≤ a ∨ a+n*3 < x :=
  (d.fence (by omega)).guard (down p (Nat.zero_le _)) k

theorem GuardedBlock.fixed (d : GuardedBlock s a n) (v : a+n*3+1 < last s) (N : ℕ) :
    GuardedBlock (expand s N) a n := by
  have q : last s ≤ (expand s N).values.length := by
    by_contra! k
    have g := expandValues_prefix s.values s.legal N (show (expand s N).values.length <
      s.values.length-1 from k)
    change (expand s N).values[(expand s N).values.length]? = _ at g
    rw [List.getElem?_eq_none le_rfl,List.getElem?_eq_getElem (by unfold last at k; omega)] at g
    contradiction
  refine ⟨d.toDormant.keep (frozen _ _) (by omega) q,?_⟩
  intro _ x j l r
  exact d.fence (by unfold last at v; omega) _ j l
    ((keep_anc (frozen s N) v).mpr r)

theorem GuardedBlock.shifted {K : ℕ} (d : GuardedBlock s a n)
    (h : Hit s K k c) (w : c ≤ a) (v : a+n*3 < last s)
    (D : Dormant (expand s N) (column h b a) n)
    (t : column h b (a+n*3+1) < (expand s N).values.length →
      ∀ j, a < j → j ≤ a+n*3 →
      anc (expand s N) 0 (column h b j) (column h b (a+n*3+1)) →
      anc s 0 j (a+n*3+1)) :
    GuardedBlock (expand s N) (column h b a) n := by
  have r (i : ℕ) (l : a ≤ i) : column h b i = i + b*(last s-c) :=
    (cut h).parentCopy_bad b (w.trans l)
  have u : column h b (a+n*3+1) = column h b a + n*3+1 := by
    rw [r _ (by omega),r _ le_rfl]; omega
  refine ⟨D,?_⟩
  intro l x p q z
  let j := a + (x-column h b a)
  have ju : a < j := by unfold j; omega
  have jv : j ≤ a+n*3 := by unfold j; omega
  have jq : column h b j = x := by
    rw [r j ju.le]
    unfold j
    rw [r _ le_rfl] at p ⊢
    omega
  refine d.fence (by unfold last at v; omega) _ ju jv (t (by rwa [u]) j ju jv ?_)
  rwa [jq,u]

#print axioms GuardedBlock.shifted

end Seed

end OneY.WeakTR
