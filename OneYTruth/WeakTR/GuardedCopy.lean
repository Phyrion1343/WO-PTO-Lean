import OneYTruth.WeakTR.DormantGuard

/-! The first column outside a dormant run may be the discarded terminal. Trace its seam separately when the first row is capped. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}


theorem Cold.back (h : Hit s 0 k c) (v : y ≤ last s) (w : c ≤ x)
    (l : column h b y < (expand s N).values.length)
    (q : anc (expand s N) 0 (column h b x) (column h b y)) : anc s 0 x y := by
  let C := badAtTerminalContext (word s) h
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) 0 t = (C.row 0).parent t :=
    fun _ g => (expandValues_parent_of_badRoot s.values s.legal N h.search 0 0 g).trans
      (by simp only [expandedMountain,lt_self_iff_false,dif_neg,not_false_eq_true,if_true]; rfl)
  have u := (ParentForest.ancestor_prefix_iff _ _ _ eq l).mp q
  rcases v.eq_or_lt with rfl|r
  · by_cases j : 0 < k
    · exact (Blocks.term_path C b (.inr ⟨le_rfl,j⟩)).mp u
    have lt : x < last s := (Cold.mono h b).lt_iff_lt.mp q.lt
    rw [move h w,move h (cut_left h).le] at u
    have g := (score_iff C.toRowMountain u.lt.ne).mpr u
    have e := lt_of_lt_of_eq g (Blocks.term_seam C b w lt)
    exact (j (lt_of_lt_of_le e (min_le_left _ _))).elim
  exact (Blocks.term_path C b (.inl r)).mp u

theorem Hot.back (h : Hot s c H p) (v : y ≤ last s)
    (l : h.atCol b y < (expand s N).values.length)
    (q : anc (expand s N) 0 (h.atCol b x) (h.atCol b y)) : anc s 0 x y := by
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) 0 t = (h.ctx.row 0).parent t :=
    fun _ g => expandValues_parent_of_badRoot s.values s.legal N h.hit.search 0 0 g
  exact (Blocks.low_path h.ctx b (Nat.zero_le _) v).mp
    ((ParentForest.ancestor_prefix_iff _ _ _ eq l).mp q)

theorem GuardedBlock.cold (d : GuardedBlock s a n) (h : Hit s 0 k c)
    (r : top s c = 1 ∨ k = 0) (l : b ≤ N) (v : a+n*3 < last s) :
    GuardedBlock (expand s N) (column h b a) n := by
  have g := d.fence (by unfold last at v; omega)
  have e := g.cold h v
  rcases e with t|t
  · exact d.shifted h t v (d.toDormant.cold h r l v (.inl t))
      (fun m _ w _ => Cold.back h v (t.trans w.le) m)
  rw [Cold.fixed h (by omega : a < c)]
  exact d.fixed (by have := cut_left h; omega) _

theorem GuardedBlock.hot (d : GuardedBlock s a n) (h : Hot s c H p)
    (r : 2 ≤ H) (l : b ≤ N) (v : a+n*3 < last s) :
    GuardedBlock (expand s N) (h.atCol b a) n := by
  have g := d.fence (by unfold last at v; omega)
  have e := g.hot h v
  rcases e with t|t
  · exact d.shifted h.hit t v (d.toDormant.hot h r l v (.inl t))
      (fun m _ _ _ => h.back v m)
  rw [show h.atCol b a = a from (cut h.hit).parentCopy_good b (show a < c by omega)]
  exact d.fixed (by have := h.lt; omega) _

#print axioms GuardedBlock.cold
#print axioms GuardedBlock.hot

end Seed

end OneY.WeakTR
