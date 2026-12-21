import OneYTruth.WeakTR.LiftGap

/-! The width and copy map are independent of the insertion of an extra row, including when the paying row itself is moved. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace LiftTail
variable (d : LiftTail s u a b H)
include d

variable {K r : ℕ}
theorem column_eq (h : Hit s K k c) (q : Hit u K r (c+b)) (_l : a ≤ c)
    (j y : ℕ) :
    column q j (y+b) = column h j y+b := by
  have t := left_of_hit h
  have e := d.end_eq (by unfold last at *;omega)
  unfold column
  rcases lt_or_ge y c with v|v
  · rw [(cut q).parentCopy_good _ (Nat.add_lt_add_right v b),(cut h).parentCopy_good _ v]
  rw [(cut q).parentCopy_bad _ (Nat.add_le_add_right v b),(cut h).parentCopy_bad _ v]
  change y+b+j*(last u-(c+b)) = y+j*(last s-c)+b
  rw [e,Nat.add_sub_add_right]
  omega

theorem after_width (h : Hit s K k c) (q : Hit u K r (c+b)) (_l : a ≤ c)
    (n : ℕ) : (expand u n).values.length = (expand s n).values.length + b := by
  have t := left_of_hit h
  have e := d.end_eq (by unfold last at *;omega)
  rw [h.width,q.width]
  change last u+n*(last u-(c+b)) = last s+n*(last s-c)+b
  rw [e,Nat.add_sub_add_right]
  omega

theorem relocate
    (h : Hit s K k c) (q : Hit u K r (c+b)) (l : a ≤ c)
    (j i : ℕ) (v : a ≤ y) (w : y < s.values.length) :
    localRef (a+b) ((par u (levelAt s u b H y i) (y+b)).map (column q j)) =
      localRef a ((par s i y).map (column h j)) := by
  have e : localRef (a+b) (par u (levelAt s u b H y i) (y+b)) = localRef a (par s i y) :=
    d.parent _ v w i
  rw [local_push q (Nat.add_le_add_right l b),local_push h l,e]
  have f : (fun z => column q j (z+(a+b))-(a+b)) =
      (fun z => column h j (z+a)-a) := by
    funext z
    rw [← Nat.add_assoc,d.column_eq h q l,Nat.add_sub_add_right]
  rw [f]


#print axioms relocate
end LiftTail

end Seed

end OneY.WeakTR
