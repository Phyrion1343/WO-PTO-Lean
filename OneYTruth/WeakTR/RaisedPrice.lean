import OneYTruth.WeakTR.AllSteps
import OneYTruth.WeakTR.NestedOrigin

/-! At a hot seam all inherited rows except the highest are strictly cheaper than the owner. The highest carries the owner itself. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem hot_ceiling (h : Hit s 1 0 c) (d : Shape s) (r : Origin s i a (last s)) (l : i ≤ ht s c) :
    Origin s i a c ∧ (i < ht s c ∧ a < c ∧ full s a c ∨ i = ht s c ∧ a = c) := by
  have t := d.lift h
  have edge : anc s (ht s c) c (last s) := by
    obtain ⟨_,z,k,e⟩ := t
    rcases Nat.eq_zero_or_pos (ht s c) with g|g
    · obtain rfl := e.resolve_right (by intro w; omega)
      rw [g]
      exact .direct k.bottom
    exact .direct (k.inner _ g (Nat.lt_succ_self _))
  have v := r.back edge l
  refine ⟨v,?_⟩
  rcases l.eq_or_lt with e|g
  · subst i
    exact .inr ⟨rfl,v.unique (.self _ _)⟩
  exact .inl ⟨g,v.nested (.self _ _) g⟩

theorem hot_pivot (h : Hit s 1 0 c) (d : Shape s) :
    ∀ i x, anc s i x (last s) → c ≤ x →
      (x = c ∧ i ≤ ht s c) ∨ (c < x ∧ i = 0 ∧ top s x = 2) := by
  intro i x a l
  rcases l.eq_or_lt with rfl|q
  · exact .inl ⟨rfl,(floor_le a).1⟩
  obtain ⟨_,z,k,e⟩ := d.lift h
  have v : i < ht s c + 1 := (floor_le a).2.trans_eq k.ht
  have u : i = 0 := by
    by_contra hy
    have w := k.inner _ (Nat.pos_of_ne_zero hy) v
    rcases ZeroY.Forest.ancestor_eq_or_below_parent w (ParentForest.ancestor_to_zeroY a) with t|t
    · omega
    have := ZeroY.Forest.ancestor_lt (band s 0 i).forest.parent_left t
    omega
  subst i
  rcases ZeroY.Forest.ancestor_eq_or_below_parent k.bottom (ParentForest.ancestor_to_zeroY a) with t|t
  · subst x
    exact .inr ⟨q,rfl,(e.resolve_left q.ne').2.top⟩
  rcases e with rfl|⟨_,w⟩
  · have := ZeroY.Forest.ancestor_lt (band s 0 0).forest.parent_left t
    omega
  rcases ZeroY.Forest.ancestor_eq_or_below_parent w.bottom t with e|e
  · omega
  have := ZeroY.Forest.ancestor_lt (band s 0 0).forest.parent_left e
  omega

#print axioms hot_pivot
#print axioms hot_ceiling

end Seed

end OneY.WeakTR
