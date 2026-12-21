import OneYTruth.WeakTR.SuffixRaised

/-! Two chips whose legs all reach corresponding owners give the same signature, even when there is no positive old row. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Chip.all_rows (h : Chip s x H y p p) (i : ℕ) :
    par s i x = if i < H then some p else none := by
  split
  next t =>
    rcases Nat.eq_zero_or_pos i with rfl|r
    · exact h.bottom
    exact h.inner i r t
  next t =>
    cases e : par s i x with
    | none => rfl
    | some w =>
      have m := (floor_le (show anc s i w x from .direct e)).2
      exact (t (m.trans_eq h.ht)).elim

theorem Chip.same_sign (h : Chip s x H y p p) (q : Chip u (x+b) H y (p+b) (p+b)) :
    signatureAt u (a+b) (x+b) = signatureAt s a x := by
  refine Prod.ext (q.ht.trans h.ht.symm) (Prod.ext (q.top.trans h.top.symm) ?_)
  funext i
  change localRef (a+b) (par u i (x+b)) = localRef a (par s i x)
  rw [h.all_rows,q.all_rows]
  split
  · simp [localRef,Nat.add_sub_add_right]
  rfl

theorem signature_fixed (d : Fixes s u n) (l : x < n) (a : ℕ) :
    signatureAt s a x = signatureAt u a x := by
  refine Prod.ext (d.height l) (Prod.ext (d.topValue l) ?_)
  funext i
  exact congrArg (localRef a) ((d.rows i).2 _ l)

theorem SameTail.before (p₀ : SameTail s u a b) (l : a ≤ y)
    (w : y < last s) (N : ℕ) :
    signatureAt (expand u N) (a+b) (y+b) = signatureAt (expand s N) a y := by
  have v : y < s.values.length := w.trans_le (Nat.sub_le _ _)
  have e := p₀.end_eq (l.trans w.le) (by unfold last at *;omega)
  rw [← signature_fixed (frozen u N) (show y+b < last u by omega),
    ← signature_fixed (frozen s N) w,p₀.sign _ l v]

#print axioms SameTail.before
#print axioms Chip.same_sign

end Seed

end OneY.WeakTR
