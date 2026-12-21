import OneYTruth.WeakTR.ExposureTest

/-! Each copy at a split is a sibling of every other copy. Its descendants have no edges into any of those other copies. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Second.images (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (l : b ≤ N) :
    Second (expand s N) a x (column h b c) := by
  have xc := q.right
  have ac := t.1.spine.lt.trans xc
  have v := cut_left h
  have k := q.1.cold h (.inr rfl) l v
  rw [Cold.fixed h ac] at k
  refine ⟨k,?_⟩
  rw [zero_parent l v,q.2,Option.map_some,Cold.fixed h xc]

theorem Second.separate (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (l : b ≤ N) (m : i ≤ N) :
    ¬anc (expand s N) j (column h i c) (column h b c) := by
  have r := q.images h t l
  have z := q.images h t m
  exact fun k => no_through r.2 z.right (down k (Nat.zero_le _))

theorem Second.internal (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (l : b ≤ N)
    (v : c < y) (w : y < last s) :
    anc (expand s N) 0 (column h b c) (column h b y) ∧
    ∀ i, i < b → ¬anc (expand s N) j (column h i c) (column h b y) := by
  have k : anc (expand s N) 0 (column h b c) (column h b y) :=
    Cold.link h (between (.direct h.1) v w) l w
  refine ⟨k,fun i r z => ?_⟩
  have u := batch_before h le_rfl (cut_left h) le_rfl (cut_left h) r
  exact q.separate (j:=0) h t l (r.le.trans l)
    (between (down z (Nat.zero_le _)) u k.lt)

#print axioms Second.internal

end Seed

end OneY.WeakTR
