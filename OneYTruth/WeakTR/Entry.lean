import OneYTruth.WeakTR.Restart

/-! A public entry in the actual word and the conditions on its user. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

structure Entry where
  z : ℕ
  A : ℕ
  T : ℕ
  f : ℕ

abbrev Entry.g (e : Entry) := e.f+1
abbrev Entry.D (e : Entry) := e.f+2
abbrev Entry.d (e : Entry) := e.f+3

structure Panel (s : ZeroY.Expr) (e : Entry) : Prop where
  link : anc s 13 e.z e.A
  topZ : top s e.z = 1
  high : 13 < ht s e.A
  main : full s e.A e.T
  topT : top s e.T = 1
  gap : e.T < e.f
  first : Chip s e.f (ht s e.T+1) 2 e.T e.T
  second : Chip s e.g (ht s e.T+1) 2 e.f e.T
  side : full s e.A e.D
  sideHigh : 13 < ht s e.D
  topD : top s e.D = 1
  third : par s 0 e.D = some e.g
  fourth : Chip s e.d (ht s e.D+1) 2 e.D e.D

structure Usable (s : ZeroY.Expr) (e : Entry) (b : ℕ) : Prop extends Panel s e where
  reach : full s e.T b
  access : anc s 0 e.f b
  skipped : ¬anc s 0 e.g b
  later : e.d < b

variable {e : Entry}

theorem Panel.work (d : Panel s e) : full s e.D e.d := by
  have := d.sideHigh
  exact .direct (d.fourth.inner _ (by omega) (Nat.lt_succ_self _))

theorem Panel.keep (d : Panel s e) (k : Fixes s u n) (l : e.d < n) : Panel u e := by
  have tf := d.gap
  have ta := d.main.lt
  have f : e.f < n := by unfold Entry.d at l; omega
  have g : e.g < n := by unfold Entry.g; unfold Entry.d at l; omega
  have t := tf.trans f
  have v := ta.trans t
  have r : e.D < n := d.work.lt.trans l
  have m : ht s e.T = ht u e.T := k.height t
  have a : ht s e.D = ht u e.D := k.height r
  refine ⟨(keep_anc k v).mp d.link,(k.topValue (d.link.lt.trans v)).symm.trans d.topZ,
    d.high.trans_eq (k.height v),keep_full k t d.main,
    (k.topValue t).symm.trans d.topT,tf,?_,?_,keep_full k r d.side,d.sideHigh.trans_eq a,
    (k.topValue r).symm.trans d.topD,(k.2 _ r).symm.trans d.third,?_⟩
  · rw [← m]; exact d.first.keep k f
  · rw [← m]; exact d.second.keep k g
  rw [← a]; exact d.fourth.keep k l

theorem Usable.advance (d : Usable s e a) (k : Fixes s u n) (l : a < n)
    (w : full u a b) : Usable u e b := by
  have p := down w (Nat.zero_le _)
  exact ⟨d.toPanel.keep k (d.later.trans l),extend (keep_full k l d.reach) w,
    ((keep_anc k l).mp d.access).trans p,
    avoid p (lt_trans (show e.g < e.d by unfold Entry.g Entry.d; omega) d.later)
      (mt (keep_anc k l).mpr d.skipped),d.later.trans w.lt⟩

theorem Chip.above (d : Chip s x (H+1) z p a) (h : Seed.ht s a = H)
    (pos : 0 < H) : full s a x := by
  rw [full,h]
  exact .direct (d.inner _ pos (Nat.lt_succ_self _))

#print axioms Usable.advance

end Seed

end OneY.WeakTR
