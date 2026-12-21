import OneYTruth.WeakTR.SuffixLast

/-! Omitting a block of a positive lift increases the height exactly on the lifted cone. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Hot
variable (d : Hot s c H p)
include d

theorem farther (v : c ≤ x) :
    d.atCol (b+1) x = d.atCol b x + (last s-c) := by
  rw [d.shift _ v,d.shift _ v,Nat.succ_mul]
  omega

theorem offset (v : c ≤ x) (w : x < last s) (l : b ≤ N) :
    let t := d.atCol b x
    let r := last s-c
    top (expand s (N+1)) (t+r) = top (expand s N) t ∧
    ht (expand s (N+1)) (t+r) =
      if d.ctx.InCone x then ht (expand s N) t + 1 else ht (expand s N) t := by
  dsimp only
  rw [← d.farther v,d.height l w,d.height (Nat.succ_le_succ l) w,
    d.tip l w,d.tip (Nat.succ_le_succ l) w]
  split <;> simp [Nat.add_assoc]

theorem width_succ (N : ℕ) :
    (expand s (N+1)).values.length = (expand s N).values.length + (last s-c) := by
  rw [d.hit.width,d.hit.width,Nat.succ_mul,last]
  omega

theorem offset_root (N : ℕ) :
    ht (expand s (N+1)) (last s) = ht (expand s N) c + 1 ∧
    ¬ SameTail (expand s N) (expand s (N+1)) c (last s-c) := by
  have e : c+(last s-c) = last s := Nat.add_sub_of_le d.lt.le
  have r := (d.offset le_rfl d.lt (Nat.zero_le N)).2
  rw [show d.atCol 0 c = c from d.root_zero,e,if_pos (show d.ctx.InCone c from d.ctx.root_inCone)] at r
  refine ⟨r,fun q => ?_⟩
  have k := q.height le_rfl (show c < (expand s N).values.length by
    rw [d.hit.width]; exact d.lt.trans_le (Nat.le_add_right _ _))
  rw [e,r] at k
  omega

#print axioms offset_root
end Hot

end Seed

end OneY.WeakTR
