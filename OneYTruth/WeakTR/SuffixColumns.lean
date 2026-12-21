import OneYTruth.WeakTR.SuffixHot

/-! Columns of internal cuts commute with translation. Their ranges start and end at the same relative positions. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ} (p₀ : SameTail s u a b)
include p₀

theorem SameTail.column_eq (h : Hit s K k c) (q : Hit u K k (c+b)) (l : a ≤ c)
    (j y : ℕ) :
    column q j (y+b) = column h j y+b := by
  have t := left_of_hit h
  have e := p₀.end_eq (l.trans t.le) (by unfold last at *;omega)
  unfold column
  rcases lt_or_ge y c with v|v
  · rw [(cut q).parentCopy_good _ (Nat.add_lt_add_right v b),(cut h).parentCopy_good _ v]
  rw [(cut q).parentCopy_bad _ (Nat.add_le_add_right v b),(cut h).parentCopy_bad _ v]
  change y+b+j*(last u-(c+b)) = y+j*(last s-c)+b
  rw [e,Nat.add_sub_add_right]
  omega

theorem SameTail.after_width (h : Hit s K k c) (q : Hit u K k (c+b)) (l : a ≤ c)
    (n : ℕ) : (expand u n).values.length = (expand s n).values.length + b := by
  have t := left_of_hit h
  have e := p₀.end_eq (l.trans t.le) (by unfold last at *;omega)
  rw [h.width,q.width]
  change last u+n*(last u-(c+b)) = last s+n*(last s-c)+b
  rw [e,Nat.add_sub_add_right]
  omega

omit p₀ in
theorem col_bound (h : Hit s K k c) (l : a ≤ c)
    (j y : ℕ) : a ≤ column h j y ↔ a ≤ y := by
  unfold column
  rcases lt_or_ge y c with v|v
  · rw [(cut h).parentCopy_good _ v]
  rw [(cut h).parentCopy_bad _ v]
  omega

#print axioms SameTail.column_eq

end Seed

end OneY.WeakTR
