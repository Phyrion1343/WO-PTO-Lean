import OneYTruth.WeakTR.LiftMore

/-! Zero-height extraction appends a closed block of unmarked columns. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

theorem flat (h : Hit s 1 0 c)
    (q : Hit u 1 0 (c+b)) (l : a ≤ c) (w₀ : Ground s) (f : Ground u)
    (t : BaseCap s c (last s)) (g : BaseCap u (c+b) (last u)) (N : ℕ) :
    Paired (expand s N) (expand u N) a b H := by
  have k := t.lt
  have v₀ : last s < s.values.length := by unfold last at *;omega
  have e := d.end_eq v₀
  have v₁ : last u < u.values.length := by rw [e,d.size]; omega
  refine d.more (n := last s) (by rw [h.width];unfold last at *;omega)
    v₀.le (d.after_width h q l N) (frozen s N) (e ▸ frozen u N) ?_
  intro x v w
  obtain ⟨j,y,r,z,rfl⟩ := old_column h w
  have z' : y+b < last u := by omega
  rcases lt_trichotomy y c with o|rfl|o
  · rw [show column h j y = y from (cut h).parentCopy_good j o] at v
    omega
  · cases j with
    | zero =>
      rw [show column h 0 y = y from (cut h).parentCopy_zero y] at v
      omega
    | succ j =>
      have u₀ := Low.seam q g (show j < N from r)
      rw [d.column_eq h q l,d.column_eq h q l] at u₀
      have s₀ := Low.seam h t (show j < N from r)
      refine ⟨?_,s₀.same_sign u₀⟩
      intro z p
      rw [s₀.all_rows] at p
      split at p
      next w =>
        have z₀ := (Option.some.inj p).symm
        have h₀ := d.positive
        have g : 1 ≤ j := by omega
        rw [z₀]
        unfold column
        rw [(cut h).parentCopy_bad _ (show y ≤ y from le_rfl)]
        change last s ≤ y+j*(last s-y)
        have := Nat.mul_le_mul_right (last s-y) g
        omega
      contradiction
  have u₀ := Low.child q g (f.flat _ _ v₁ g _ (Nat.add_lt_add_right o b) z') z' r
  rw [d.column_eq h q l,d.column_eq h q l] at u₀
  have s₀ := Low.child h t (w₀.flat _ _ v₀ t _ o z) z r
  refine ⟨?_,s₀.same_sign u₀⟩
  intro z p
  rw [s₀.all_rows] at p
  split at p
  next w =>
    have z₀ := (Option.some.inj p).symm
    have h₀ := d.positive
    have g : 1 ≤ j := by omega
    rw [z₀]
    unfold column
    rw [(cut h).parentCopy_bad _ (show c ≤ c from le_rfl)]
    change last s ≤ c+j*(last s-c)
    have := Nat.mul_le_mul_right (last s-c) g
    omega
  contradiction

#print axioms flat
end Paired

end Seed

end OneY.WeakTR
