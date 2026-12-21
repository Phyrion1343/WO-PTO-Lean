import OneYTruth.WeakTR.ShiftedValues

/-! Dormant groups form an intact consecutive initial portion of their owner's work. Cuts outside this interval move the entire portion by one offset. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

abbrev fstCol (a i : ℕ) := a + (i*3+1)
abbrev sndCol (a i : ℕ) := a + (i*3+2)
abbrev endCol (a i : ℕ) := a + (i*3+3)

structure Dormant (s : ZeroY.Expr) (a n : ℕ) : Prop where
  live : a + n*3 < s.values.length
  tall : 2 ≤ ht s a
  head : top s a = 1
  packets : ∀ i, i < n → Resting s a (fstCol a i) (sndCol a i) (endCol a i)

theorem dormant (m : ℕ) : Dormant (F m) 7 (m+1) := by
  have d := resting (le_refl m)
  refine ⟨by rw [theta_width]; omega,d.tall,d.head,?_⟩
  intro i l
  convert resting (Nat.le_of_lt_succ l) using 1
  · rw [f_eq]; unfold fstCol; omega
  · rw [g_eq]; unfold sndCol; omega
  rw [t_eq]; unfold endCol; omega

theorem Dormant.keep (d : Dormant s a n) (h : Fixes s u k)
    (l : a + n*3 < k) (v : k ≤ u.values.length) : Dormant u a n := by
  have p : a < k := by omega
  refine ⟨l.trans_le v,d.tall.trans_eq (h.height p),(h.topValue p).symm.trans d.head,?_⟩
  exact fun i w => (d.packets i w).keep h (by unfold endCol; omega)

theorem Dormant.shorten (d : Dormant s a n) (w : m ≤ n) : Dormant s a m :=
  ⟨by have := d.live; omega,d.tall,d.head,fun i l => d.packets i (l.trans_le w)⟩

theorem Dormant.translate (d : Dormant s a n)
    (l : f (a+n*3) < u.values.length)
    (rigid : ∀ j, j ≤ n*3 → f (a+j) = f a + j)
    (height : ht s a ≤ ht u (f a)) (topEq : top u (f a) = top s a)
    (packet : ∀ i, i < n →
      Resting u (f a) (f (fstCol a i)) (f (sndCol a i)) (f (endCol a i))) :
    Dormant u (f a) n := by
  rw [rigid _ le_rfl] at l
  refine ⟨l,d.tall.trans height,topEq.trans d.head,?_⟩
  intro i w
  have z := packet i w
  unfold fstCol sndCol endCol at *
  rwa [rigid _ (by omega),rigid _ (by omega),rigid _ (by omega)] at z

theorem Dormant.open_last (d : Dormant s a (n+1)) :
    Hit (crop s (endCol a n)) 0 1 a ∧ Dormant (crop s (sndCol a n)) a n ∧
      Hot (crop s (sndCol a n)) a (ht s a) (fstCol a n) := by
  have v := d.live
  have r := d.packets n (Nat.lt_succ_self _)
  have k := cropped s (sndCol a n)
  have l : sndCol a n < s.values.length := by unfold sndCol; omega
  have p : a < sndCol a n + 1 := by unfold sndCol; omega
  refine ⟨bad_crop (by unfold endCol; omega) r.pays,(d.shorten (Nat.le_succ _)).keep k
    (by unfold sndCol; omega) (crop_len l).ge,r.high,(k.height p).symm,
    (k.topValue p).symm.trans d.head,?_⟩
  rw [last,crop_len l,Nat.add_sub_cancel]
  exact r.second.keep k (Nat.lt_succ_self _)

#print axioms Dormant.open_last

end Seed

end OneY.WeakTR
