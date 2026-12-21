import OneYTruth.WeakTR.SuffixImages

/-! All translated parents after an ordinary internal payment agree. At the seam use the previous terminal only below the paid row. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cold.seam_eq (h : Hit s 0 k c) (l : j+1 ≤ N) (v : i < k) :
    par (expand s N) i (column h (j+1) c) = (par s i (last s)).map (column h j) := by
  rw [Cold.next]
  have w := Cold.reaches h l
  rw [Cold.move h (cut_left h).le] at w ⊢
  exact (expandValues_parent_of_badRoot _ _ N h.search 0 i w).trans
    (badAtTerminal_seam_parent_below _ h v j)

theorem SameTail.cold_parent (p₀ : SameTail s u a b) (h : Hit s 0 k c)
    (q : Hit u 0 k (c+b)) (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) (i : ℕ) :
    localRef (a+b) (par (expand u N) i (column q j (y+b))) =
      localRef a (par (expand s N) i (column h j y)) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := p₀.end_eq (v.trans w.le) e
  have z : y+b < last u := by omega
  have d := p₀.relocate h q l j i v (w.trans e)
  by_cases m : y = c
  · subst y
    rcases le_or_gt k i with k'|k'
    · have e₁ : par (expand s N) i (column h j c) = (par s i c).map (column h j) :=
        (column_rows h r w 0 i (fun _ => k')).2
      have e₂ : par (expand u N) i (column q j (c+b)) = (par u i (c+b)).map (column q j) :=
        (column_rows q r z 0 i (fun _ => k')).2
      rw [e₁,e₂]
      exact d
    cases j with
    | zero =>
      rw [Cold.col_zero,Cold.col_zero,
        ← show par s i c = par (expand s N) i c from ((frozen _ _).rows i).2 _ w,
        ← show par u i (c+b) = par (expand u N) i (c+b) from ((frozen _ _).rows i).2 _ z]
      exact congrArg (fun h => h.2.2 i) (p₀.sign c l (w.trans e))
    | succ j =>
      rw [Cold.seam_eq h r k',Cold.seam_eq q r k',t]
      exact p₀.relocate h q l j i (v.trans w.le) e
  rw [Cold.leg h r w (.inl m) i,Cold.leg q r z (.inl (by omega)) i]
  exact d

#print axioms SameTail.cold_parent

end Seed

end OneY.WeakTR
