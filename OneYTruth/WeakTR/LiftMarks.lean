import OneYTruth.WeakTR.LiftOrdinary

/-! Reading heights and marks after a cold copy, including the portion before the copied block. -/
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

theorem cold_sizes (h : Hit s 0 k c) (q : Hit u 0 r (c+b)) (l : a ≤ c)
    (v : a ≤ y) (w : y < last s) (t : j ≤ N) :
    ht (expand u N) (column h j y+b) = ht u (y+b) ∧
    ht (expand s N) (column h j y) = ht s y ∧
    top (expand u N) (column h j y+b) = top (expand s N) (column h j y) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have f := d.end_eq e
  have z : y+b < last u := by omega
  rw [← d.column_eq h q l]
  exact ⟨(Cold.profile q t z).1,(Cold.profile h t w).1,
    (Cold.profile q t z).2.trans ((d.tip y v (w.trans e)).trans (Cold.profile h t w).2.symm)⟩

theorem cold_mark (h : Hit s 0 k c) (q : Hit u 0 r (c+b)) (l : a ≤ c)
    (v : a ≤ y) (w : y < last s) (t : j ≤ N) :
    marked (expand s N) (expand u N) b (column h j y) ↔ marked s u b y := by
  obtain ⟨e,g,_⟩ := d.cold_sizes h q l v w t
  unfold marked
  rw [e,g]

omit d in
theorem propagate {s u : ZeroY.Expr} (b a H : ℕ)
    (step : ∀ x y, a ≤ x → y < s.values.length → par s H y = some x →
      (marked s u b x ↔ marked s u b y)) :
    ∀ x y, a ≤ x → y < s.values.length → anc s H x y →
      (marked s u b x ↔ marked s u b y) := by
  intro x y l v h
  induction h with
  | direct p => exact step _ _ l v p
  | step t p ih =>
    have f := (show anc s H _ _ from .direct p).lt
    exact (ih (f.trans v)).trans (step _ _ (l.trans t.lt.le) v p)

#print axioms cold_mark
#print axioms propagate
end Paired

end Seed

end OneY.WeakTR
