import OneYTruth.WeakTR.SplitSiblings

/-! All root copies at a zero-row split inherit the same strictly shorter interval of lower descendants. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def EndBelow (s : ZeroY.Expr) (x n : ℕ) : Prop :=
  x < n ∧ n ≤ s.values.length ∧ (∀ y, x < y → y < n → anc s 0 x y) ∧
    ∀ y, n ≤ y → y < s.values.length → ¬anc s 0 x y

theorem Second.end_old (h : Hit s 0 0 c) :
    EndBelow s c s.values.length := by
  have k := cut_left h
  have t : last s < s.values.length := by unfold last at *; omega
  refine ⟨k.trans t,le_rfl,?_,fun _ l g => (l.not_gt g).elim⟩
  intro y u v
  have e : anc s 0 c (last s) := .direct h.1
  rcases (show y ≤ last s by unfold last;omega).eq_or_lt with rfl|w
  · exact e
  exact between e u w

theorem Second.end_new (h : Hit s 0 0 c) (q : Second s a x c) (t : Front s a x) (l : b ≤ N) :
    EndBelow (expand s N) (column h b c) (column h b (last s)) := by
  have e := cut_left h
  have w := Cold.finish_lt h b
  have u : column h b (last s) ≤ (expand s N).values.length := by
    rw [← Cold.finish_eq h N,Cold.finish,Cold.move h e.le,Cold.move h e.le]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _
  refine ⟨w,u,?_,?_⟩
  · intro y i j
    obtain ⟨z,v,r,rfl⟩ := Cold.strip h b i.le j.le
    have k := (Cold.mono h b).lt_iff_lt.mp i
    have p := (Cold.mono h b).lt_iff_lt.mp j
    exact (q.internal (j:=0) h t l k p).1
  intro y i j r
  have m : b < N := by
    by_contra! p
    obtain rfl := le_antisymm p l
    exact j.not_ge ((Cold.finish_eq h _).symm.trans_le i)
  rw [← Cold.next h b] at i
  have z := batch_before h le_rfl e le_rfl e (Nat.lt_succ_self b)
  refine q.separate (j:=0) h t m l ?_
  rcases i.eq_or_lt with rfl|v
  · exact r
  exact between r z v

#print axioms Second.end_new

end Seed

end OneY.WeakTR
