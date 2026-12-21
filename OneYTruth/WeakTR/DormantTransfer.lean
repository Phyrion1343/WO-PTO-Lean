import OneYTruth.WeakTR.DormantBlock

/-! Both kinds of complete copies preserve all unopened groups together. When the cut is to their right they are fixed. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Dormant.cold (d : Dormant s a n) (h : Hit s 0 k c)
    (r : top s c = 1 ∨ k = 0) (l : b ≤ N) (v : a+n*3 < last s)
    (e : c ≤ a ∨ a+n*3 < c) : Dormant (expand s N) (column h b a) n := by
  have w : a < last s := by omega
  obtain ⟨height,head⟩ := Cold.profile h l w
  refine d.translate (f:=column h b) (Cold.fresh h l v) ?_ height.ge head ?_
  · intro j t
    rcases e with g|g
    · rw [Cold.move h (show c ≤ a+j by omega),Cold.move h g]; omega
    rw [Cold.fixed h (show a+j < c by omega),Cold.fixed h (show a < c by omega)]
  intro i t
  exact (d.packets i t).cold h r l (by unfold endCol; omega) (by unfold endCol; omega)

theorem Dormant.hot (d : Dormant s a n) (h : Hot s c H p)
    (r : 2 ≤ H) (l : b ≤ N) (v : a+n*3 < last s)
    (e : c ≤ a ∨ a+n*3 < c) : Dormant (expand s N) (h.atCol b a) n := by
  have w : a < last s := by omega
  refine d.translate (f:=h.atCol b) (h.in_range l v) ?_ (h.deeper l w) (h.tip l w) ?_
  · intro j t
    rcases e with g|g
    · rw [h.shift b (show c ≤ a+j by omega),h.shift b g]; omega
    exact ((cut h.hit).parentCopy_good b (show a+j < c by omega)).trans
      (congrArg (· + j) ((cut h.hit).parentCopy_good b (show a < c by omega)).symm)
  intro i t
  exact (d.packets i t).hot h r l (by unfold endCol; omega) (by unfold endCol; omega)

theorem Dormant.again (d : Dormant s a (n+1)) (l : b ≤ N) :
    let w := expand (crop s (sndCol a n)) N
    let j := a + b*(n*3+2)
    Dormant w j n ∧ ht w j = ht s a+b := by
  obtain ⟨_,d',h⟩ := d.open_last
  have m : last (crop s (sndCol a n)) = sndCol a n := by
    rw [last,crop_len (by have := d.live; unfold sndCol; omega),Nat.add_sub_cancel]
  have k := d'.hot h d.tall l (by rw [m]; unfold sndCol; omega) (.inl le_rfl)
  have p := h.height l h.lt
  rw [if_pos (show h.ctx.InCone a from h.ctx.root_inCone),h.base] at p
  have e : h.atCol b a = a + b*(n*3+2) := by
    rw [h.shift b le_rfl,m,show sndCol a n - a = n*3+2 by unfold sndCol; omega]
  rw [e] at k p
  exact ⟨k,p⟩

#print axioms Dormant.hot
#print axioms Dormant.cold
#print axioms Dormant.again

end Seed

end OneY.WeakTR
