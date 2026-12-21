import OneYTruth.WeakTR.RootBand

/-! Adjoin the original terminal in its displaced position. Unlike a copied first column this virtual terminal retains all rows including the paying one. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Cold
variable (h : Hit s 0 k c)
include h

def finish (h : Hit s 0 k c) (n : ℕ) := column h n (last s)

def frame (h : Hit s 0 k c) (n i x : ℕ) :=
  if x < finish h n then par (expand s n) i x
  else (par s i (last s)).map (column h n)

theorem finish_eq (n : ℕ) : finish h n = (expand s n).values.length := by
  rw [finish,move h (cut_left h).le,h.width]

theorem finish_zero : finish h 0 = last s := col_zero h _

theorem finish_lt (n : ℕ) : column h n c < finish h n := mono h _ (cut_left h)

theorem finish_next (n : ℕ) : finish h (n+1) = finish h n + (last s-c) := by
  unfold finish
  rw [move h (cut_left h).le,move h (cut_left h).le,Nat.succ_mul]
  omega

theorem growing (n : ℕ) : finish h n < finish h (n+1) := by
  rw [finish_next]
  have := cut_left h
  omega

theorem virtual (n i : ℕ) :
    frame h n i (finish h n) = (par s i (last s)).map (column h n) :=
  if_neg (Nat.lt_irrefl _)

theorem original (i x : ℕ) (l : x ≤ last s) : frame h 0 i x = par s i x := by
  rcases l.eq_or_lt with rfl|l
  · rw [← finish_zero h,virtual,finish_zero]
    cases par s i (last s) <;> simp [col_zero]
  rw [frame,finish_zero,if_pos l]
  exact (((frozen s 0).rows i).2 _ l).symm

theorem read_inside (l : b ≤ n) (v : x < last s) :
    frame h n i (column h b x) = par (expand s n) i (column h b x) :=
  if_pos (by rw [finish_eq]; exact fresh h l v)

theorem new_low (n : ℕ) (r : i < k) :
    frame h (n+1) i (finish h n) = frame h n i (finish h n) := by
  have w := reaches h (Nat.lt_succ_self n)
  rw [virtual,frame,if_pos (growing h n),finish,move h (cut_left h).le]
  rw [move h (cut_left h).le] at w
  exact (expandValues_parent_of_badRoot s.values s.legal (n+1) h.search 0 i w).trans
    (badAtTerminal_seam_parent_below _ h r n)

theorem keep_before (n i : ℕ) (l : x < finish h n) :
    frame h (n+1) i x = frame h n i x := by
  have l' := l.trans (growing h n)
  rw [frame, if_pos l', frame, if_pos l]
  rw [finish_eq] at l l'
  exact (expandValues_parent_of_badRoot s.values s.legal (n+1) h.search 0 i l').trans
    (expandValues_parent_of_badRoot s.values s.legal n h.search 0 i l).symm

def place (a u z : ℕ) := if z < a then z else u + (z - a)

theorem place_column (n x : ℕ) :
    place (column h n c) (finish h n) (column h n x) = column h (n+1) x := by
  by_cases l : x < c
  · rw [place,if_pos (mono h n l),fixed h l,fixed h l]
  rw [finish,move h (cut_left h).le,move h le_rfl,move h (Nat.le_of_not_gt l),
    move h (Nat.le_of_not_gt l),Nat.succ_mul]
  have := cut_left h
  unfold place
  split <;> omega

#print axioms new_low
end Cold

end Seed

end OneY.WeakTR
