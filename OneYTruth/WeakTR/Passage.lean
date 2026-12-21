import OneYTruth.WeakTR.Recall

/-! Two maps to the same endpoint. One restores a closure and one carries its actual arguments. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {q : ℕ → ℕ}

theorem Batch.behind (d : Batch s u c k N q) (p : 0 < k) (v : 0 < j) (r : j ≤ N) :
    anc u 0 c (q j) := by
  have l := d.route 0 j 0 v r p
  rw [d.first] at l; exact l

theorem Batch.recall (d : Batch s u c k N q) (p : 0 < k) (h : top s c = 1)
    (v : 0 < j) (r : j ≤ N) : Carry s u (c+1) (redirect c (q j)) := by
  have l : c+1 ≤ last s := d.paid.lt
  exact redirect_carry (combine d.stays (show Fixes u u (last s) from
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩) l l) (d.lt_new d.paid.lt v) h
    ((d.heads _ r).trans h) (d.heights _ r) (d.behind p v r)
    (fun _ _ a => d.stored _ _ a _ r)

structure Door (s u : ZeroY.Expr) (c k : ℕ) : Prop where
  step : StrictDescent u s
  endAt : last u = last s
  same : Fixes s u (last s)
  restore : Carry s u (c+1) (redirect c (last u))
  pay : anc s k c (last s)
  reach : anc u 0 c (last u)
  link : ∀ {x i}, anc s i x (last s) → i < k → anc u i x (last u)

theorem enter (d : anc s k c (last s)) (p : 0 < k) (h : top s c = 1) :
    ∃ u, Door s u c k := by
  obtain ⟨u,q,a⟩ := batch d (Nat.succ_pos 0)
  refine ⟨u,a.step,a.target.trans a.one,a.stays,?_,d,?_,?_⟩
  · rw [a.target]; exact a.recall p h a.pos le_rfl
  · rw [a.target]; exact a.behind p a.pos le_rfl
  intro x i r t
  rw [a.target]; exact a.arrivals _ _ r t

#print axioms enter

end Seed

end OneY.WeakTR
