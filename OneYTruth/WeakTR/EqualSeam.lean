import OneYTruth.WeakTR.OrdinarySeam

/-! The only seam that can attain the top price is the owner's own leg. No second sender can use that price at the same terminal. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem hot_price (h : Hit s 1 0 c) (d : Shape s)
    (q : Origin s i a x) (v : anc s i x (last s)) :
    (a < c ∧ full s a c ∧ Origin s i a c) ∨
    (a = c ∧ x = c ∧ i = ht s c) := by
  obtain ⟨_,p,t,_⟩ := d.lift h
  have u : i ≤ ht s c := Nat.le_of_lt_succ ((floor_le v).2.trans_eq t.ht)
  obtain ⟨e,k⟩ := hot_ceiling h d (q.edge v le_rfl) u
  rcases k with ⟨_,l,g⟩|⟨rfl,rfl⟩
  · exact .inl ⟨l,g,e⟩
  rcases q.2 with rfl|g
  · exact .inr ⟨rfl,rfl,rfl⟩
  obtain ⟨_,p,t,b⟩ := d.lift h
  rcases hot_pivot h d _ _ v g.lt.le with ⟨eq,_⟩|⟨_,z,_⟩
  · exact (g.lt.ne' eq).elim
  have j := b.resolve_right (by intro w; omega)
  subst p
  rw [z] at v
  rcases ZeroY.Forest.ancestor_eq_or_below_parent t.bottom (ParentForest.ancestor_to_zeroY v)
      with eq|v
  · exact (g.lt.ne' eq).elim
  exact (g.lt.asymm (ZeroY.Forest.ancestor_lt (band s 0 0).forest.parent_left v)).elim

#print axioms hot_price

end Seed

end OneY.WeakTR
