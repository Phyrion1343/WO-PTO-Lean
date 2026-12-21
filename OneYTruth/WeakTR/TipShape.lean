import OneYTruth.WeakTR.ThinTips

/-! A top with value two can pay at height zero when its bottom parent is its own sponsor. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem low_leaf {h : ℕ} (u : Chip s x (h+1) 2 p a) (d : 0 < h ∨ h = 0 ∧ p = a)
    (e : ht s a = h) (v : top s a = 1) : BadAt (word s) 1 0 x a := by
  let M := mountain (word s).row (word s).positive
  have j : M.height x = h+1 := u.ht
  have r : M.topForest.parent x = some a := by
    rw [M.topForest_parent_some_iff,j,Nat.add_sub_cancel]
    exact ⟨Nat.succ_pos _,(M.rootAt_eq_iff_path e).mpr (.inl
      ((show anc s h a x from by
        rcases d with r|r
        · exact .direct (u.inner _ r (Nat.lt_succ_self _))
        · obtain ⟨rfl,rfl⟩ := r; exact .direct u.bottom)))⟩
  refine ⟨?_,u.top.trans (congrArg (·+1) v).symm⟩
  change (rawExtract (word s).row (word s).positive).forest.parent x = _
  rw [rawExtract_parent_eq_topForest]
  apply (restrictedParent_some_iff M.topForest (topValue (word s).row) x a).mpr
  change topValue (word s).row a = 1 at v
  rw [u.top,v]
  refine ⟨Relation.TransGen.single r,by decide,by decide,?_⟩
  intro q w _ _
  rcases ZeroY.Forest.ancestor_eq_or_below_parent r w with k|k
  · omega
  exact (ZeroY.Forest.ancestor_lt M.topForest.parent_left k).le


def Cap (s : ZeroY.Expr) (x a : ℕ) := top s a = 1 ∧ ∃ p,
  Chip s x (ht s a+1) 2 p a ∧ (p = a ∨ 0 < ht s a ∧ Chip s p (ht s a+1) 2 a a)
theorem Cap.fires (c : Cap s x a) : BadAt (word s) 1 0 x a := by
  obtain ⟨h,p,t,l⟩ := c
  refine low_leaf t ?_ rfl h
  rcases l with eq|q
  · subst p
    rcases Nat.eq_zero_or_pos (ht s a) with w|w
    · exact .inr ⟨w,rfl⟩
    exact .inl w
  exact .inl q.1

structure Shape (s : ZeroY.Expr) : Prop where
  tip : ∀ x, x < s.values.length → top s x = 1 ∨ ∃ a, Cap s x a
  target : ∀ i x y, 0 < i → x < s.values.length → par s i x = some y → top s y = 1

theorem Shape.classify (d : Shape s) (l : s.values ≠ []) :
    (par s 0 (last s) = none) ∨
    (∃ k c, Hit s 0 k c ∧ (top s c = 1 ∨ k = 0)) ∨
    (∃ a H p, Hot s a H p) ∨
    (∃ a, ht s a = 0 ∧ top s a = 1 ∧ Chip s (last s) 1 2 a a ∧ Hit s 1 0 a) := by
  have b : last s < s.values.length := by have := List.length_pos_iff.mpr l; unfold last; omega
  rcases d.tip _ b with e|⟨a,h⟩
  · cases eq : par s 0 (last s) with
    | none => exact .inl rfl
    | some p =>
      have j : 1 < (word s).row.value (last s) := by
        have r := (word s).row.parent_values eq
        exact Nat.lt_of_le_of_lt ((word s).positive p) r.2
      obtain ⟨r,c,k⟩ := badAt_of_top_one _ j e
      refine .inr (.inl ⟨r,c,k,?_⟩)
      rcases Nat.eq_zero_or_pos r with rfl|r
      · exact .inr rfl
      exact .inl (d.target _ _ _ r b k.1)
  have k := h.fires
  obtain ⟨q,p,t,f⟩ := h
  rcases Nat.eq_zero_or_pos (ht s a) with w|w
  · have eq := f.resolve_right (fun t => (show ¬ 0 < ht s a by omega) t.1)
    subst p
    rw [w] at t
    exact .inr (.inr (.inr ⟨a,w,q,t,k⟩))
  exact .inr (.inr (.inl ⟨a,_,p,w,rfl,q,t⟩))

#print axioms Shape.classify

end Seed

end OneY.WeakTR
