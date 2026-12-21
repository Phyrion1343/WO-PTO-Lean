import OneYTruth.WeakTR.BottomProjection

/-! The source of a front chip is unique as a position, even when the owner remains to the left. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem source_pos {K : ℕ} (h : Hit s K k c) (l : x < last s) (v : y < last s)
    (e : column h b x = column h j y) :
    x = y ∧ (x < c ∨ b = j) := by
  rcases lt_or_ge x c with t|t
  · rw [show column h b x = x from (cut h).parentCopy_good _ t] at e
    rcases lt_or_ge y c with a|a
    · exact ⟨e.trans ((cut h).parentCopy_good _ a),.inl t⟩
    unfold column at e
    rw [(cut h).parentCopy_bad _ a] at e
    omega
  rcases lt_or_ge y c with a|a
  · unfold column at e
    rw [(cut h).parentCopy_bad _ t,(cut h).parentCopy_good _ a] at e
    omega
  obtain ⟨p,q⟩ := same_batch h t l a v e
  exact ⟨q,.inr p⟩

theorem Second.of_front (e : Second s a x y) (v : x ≠ a) :
    Front s a x := by
  rcases e.1.bottom with k|⟨z,g,t,r,_⟩
  · exact (v (Option.some.inj (e.2.symm.trans k))).elim
  obtain rfl := Option.some.inj (e.2.symm.trans g)
  exact ⟨t,r⟩

theorem Second.of_bottom {h : Hit s 0 0 c} (d : Shape s)
    (j : x < last s) (t : Front s a x)
    (m : y ∈ children (expand s N) (column h b a) (column h b x)) :
    ∃ z i, z < last s ∧ Second s a x z ∧ y = column h i z ∧ (x < c ∨ b = i) ∧ i ≤ N := by
  obtain ⟨v,p⟩ := child_iff.mp m
  obtain ⟨i,z,q,r,u,w,e,g,k,a₁⟩ := zero_second d h v p
  obtain ⟨rfl,_⟩ := source_pos h (t.1.spine.lt.trans j) (a₁.1.spine.lt.trans w) g
  obtain ⟨rfl,f⟩ := source_pos h j (a₁.right.trans w) k
  exact ⟨z,i,w,a₁,e,f,u⟩

#print axioms Second.of_bottom

end Seed

end OneY.WeakTR
