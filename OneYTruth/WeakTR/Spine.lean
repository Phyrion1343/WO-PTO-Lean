import OneYTruth.WeakTR.Prefix

/-! A chain of actual roots of arbitrary finite length after one upper-layer step. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

namespace Hot
variable (h : Hot s a H p)
include h

abbrev root (b : ℕ) := h.atCol b a

theorem root_zero : h.root 0 = a := (cut h.hit).parentCopy_zero _

theorem root_one : h.root 1 = last s := by
  rw [root,h.seam_eq]
  exact (cut h.hit).parentCopy_zero _

theorem root_height (l : b ≤ N) : ht (expand s N) (h.root b) = H+b := by
  rw [root,h.height l h.lt,if_pos (show h.ctx.InCone a from h.ctx.root_inCone),h.base]

theorem root_top (l : b ≤ N) : top (expand s N) (h.root b) = 1 :=
  (h.tip l h.lt).trans h.head

theorem root_mono : StrictMono h.root := by
  apply strictMono_nat_of_lt_succ
  intro b
  have w := h.lt
  rw [root,root,h.shift _ le_rfl,h.shift _ le_rfl,Nat.succ_mul]
  omega

theorem root_full (l : b < N) :
    full (expand s N) (h.root b) (h.root (b+1)) := by
  rw [full,h.root_height l.le]
  exact .direct ((h.seam l).inner (H+b) (Nat.add_pos_left h.pos _) (by omega))

theorem span (l : b < j) (v : j ≤ N) :
    full (expand s N) (h.root b) (h.root j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := h.root_full (N:=N) (b:=j) v
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|w
    · exact t
    exact extend (ih w (by omega)) t

theorem on_path (l : 0 < j) (v : j ≤ N) :
    anc (expand s N) 0 p (h.root j) := by
  have r : par (expand s N) 0 (h.root 1) = some p :=
    (h.seam (b:=0) (l.trans_le v)).bottom.trans (congrArg some ((cut h.hit).parentCopy_zero _))
  rcases (show 1 ≤ j from l).eq_or_lt with e|e
  · rw [← e]; exact .direct r
  exact (ParentForest.Ancestor.direct (F:=(word (expand s N)).row.forest) r).trans
    (down (h.span e v) (Nat.zero_le _))

theorem bypass (l : 0 < j) (v : j ≤ N) (d : p < x) (k : x < last s) :
    ¬anc (expand s N) 0 x (h.root j) := by
  have r : par (expand s N) 0 (h.root 1) = some p :=
    (h.seam (b:=0) (l.trans_le v)).bottom.trans (congrArg some ((cut h.hit).parentCopy_zero _))
  rcases (show 1 ≤ j from l).eq_or_lt with e|e
  · rw [← e]; exact no_through r d
  exact avoid (down (h.span e v) (Nat.zero_le _)) (h.root_one.symm ▸ k) (no_through r d)

end Hot
#print axioms Hot.span
#print axioms Hot.bypass

end Seed

end OneY.WeakTR
