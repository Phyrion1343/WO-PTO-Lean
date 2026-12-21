import OneYTruth.WeakTR.SuffixChip

/-! Ground lifts with a zero-height owner have only head, seam and direct-child columns. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem SameTail.flat (p₀ : SameTail s u a b) (h : Hit s 1 0 c)
    (q : Hit u 1 0 (c+b)) (l : a ≤ c) (d : Ground s) (f : Ground u)
    (t : BaseCap s c (last s)) (g : BaseCap u (c+b) (last u)) (N : ℕ) :
    SameTail (expand s N) (expand u N) a b := by
  have k := t.lt
  have v₀ : last s < s.values.length := by unfold last at *;omega
  have e := p₀.end_eq (l.trans k.le) v₀
  have v₁ : last u < u.values.length := by rw [e,p₀.size]; omega
  refine ⟨by rw [h.width];unfold last at *;omega,p₀.after_width h q l N,?_⟩
  intro x v w
  obtain ⟨j,y,r,z,rfl⟩ := old_column h w
  have m := (col_bound h l j y).mp v
  have z' : y+b < last u := by omega
  rcases lt_trichotomy y c with o|rfl|o
  · rw [show column h j y = y from (cut h).parentCopy_good j o]
    exact p₀.before m z N
  · cases j with
    | zero =>
      rw [show column h 0 y = y from (cut h).parentCopy_zero y]
      exact p₀.before m z N
    | succ j =>
      have u₀ := Low.seam q g (show j < N from r)
      rw [p₀.column_eq h q l,p₀.column_eq h q l] at u₀
      exact (Low.seam h t (show j < N from r)).same_sign u₀
  have u₀ := Low.child q g (f.flat _ _ v₁ g _ (Nat.add_lt_add_right o b) z') z' r
  rw [p₀.column_eq h q l,p₀.column_eq h q l] at u₀
  exact (Low.child h t (d.flat _ _ v₀ t _ o z) z r).same_sign u₀

#print axioms SameTail.flat

end Seed

end OneY.WeakTR
