import OneYTruth.WeakTR.LocalExtent

/-! For an ordinary expansion, omit the first block. Translation then identifies its remaining suffix with the previous choice. -/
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

theorem translated (v : c ≤ x) (w : x < last s) (l : b ≤ N) :
    let d := last s-c
    column h (b+1) x = column h b x + d ∧
    ht (expand s (N+1)) (column h (b+1) x) = ht (expand s N) (column h b x) ∧
    top (expand s (N+1)) (column h (b+1) x) = top (expand s N) (column h b x) := by
  have p := profile h l w
  have q := profile h (Nat.succ_le_succ l) w
  exact ⟨by rw [move h v,move h v,Nat.succ_mul]; omega,
    q.1.trans p.1.symm,q.2.trans p.2.symm⟩

theorem cover_suffix (v : c ≤ y) (w : y < (expand s N).values.length) :
    ∃ b x, b ≤ N ∧ c ≤ x ∧ x < last s ∧ column h b x = y := by
  obtain ⟨b,x,l,r,rfl⟩ := old_column h w
  exact ⟨b,x,l,le_of_not_gt (fun t => v.not_gt ((fixed h t).trans_lt t)),r,rfl⟩

theorem short_column (v : c ≤ y) (w : y < (expand s N).values.length) :
    let d := last s-c
    ht (expand s (N+1)) (y+d) = ht (expand s N) y ∧
    top (expand s (N+1)) (y+d) = top (expand s N) y := by
  obtain ⟨b,x,l,u,g,rfl⟩ := cover_suffix h v w
  obtain ⟨r,k⟩ := translated h u g l
  rw [r] at k
  exact k

theorem short_width (N : ℕ) :
    (expand s (N+1)).values.length = (expand s N).values.length + (last s-c) := by
  rw [← finish_eq h,← finish_eq h,finish_next h]

#print axioms short_column
end Cold

end Seed

end OneY.WeakTR
