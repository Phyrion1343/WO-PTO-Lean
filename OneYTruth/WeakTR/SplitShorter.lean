import OneYTruth.WeakTR.SplitWidth

/-! A split preserves every surviving parent equation inside the subtree. Only the old final child is consumed. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def CropMap (s u : ZeroY.Expr) (a n x m : ℕ) (f : ℕ → ℕ) : Prop :=
  EndBelow s a n ∧ EndBelow u x m ∧ m-x+1 = n-a ∧
  (∀ y, a ≤ y → y+1 < n → f y = x + (y-a) ∧
    ht u (f y) = ht s y ∧ top u (f y) = top s y ∧
      ∀ r, par u r (f y) = (par s r y).map f) ∧
  (∀ y, y < a → f y = y)

theorem Second.shorter (h : Hit s 0 0 c) (q : Second s a x c) (t : Front s a x)
    (l : b ≤ N) : CropMap s (expand s N) c s.values.length
      (column h b c) (column h b (last s)) (column h b) := by
  have u := cut_left h
  refine ⟨Second.end_old h,q.end_new h t l,?_,?_,fun _ p => Cold.fixed h p⟩
  · rw [Cold.move h u.le,Cold.move h le_rfl]
    unfold last at *
    omega
  intro y p v
  have w : y < last s := by unfold last;omega
  obtain ⟨j,k⟩ := Cold.profile h l w
  refine ⟨?_,j,k,zero_parent l w⟩
  rw [Cold.move h p,Cold.move h le_rfl]
  omega

theorem EndBelow.unique (d : EndBelow s x n) (e : EndBelow s x m) :
    n = m := by
  rcases lt_trichotomy n m with t|v|t
  · exact (d.2.2.2 n le_rfl (t.trans_le e.2.1) (e.2.2.1 n d.1 t)).elim
  · exact v
  exact (e.2.2.2 m le_rfl (t.trans_le d.2.1) (d.2.2.1 m e.1 t)).elim

#print axioms Second.shorter

end Seed

end OneY.WeakTR
