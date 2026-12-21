import OneYTruth.WeakTR.AllShapes

/-! A disjoint readout of payments in all finite descendants. A nontrivial lift always belongs to the actual owner of the last column. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.tall (q : Cap s x a) : ht s x = ht s a+1 := by
  obtain ⟨_,_,t,_⟩ := q
  exact t.ht

theorem Cap.spine (q : Cap s x a) : full s a x := by
  obtain ⟨_,_,t,h⟩ := q
  rcases Nat.eq_zero_or_pos (ht s a) with z|z
  · rw [full,z]
    have g := h.resolve_right (fun g => (by omega : ¬ 0 < ht s a) g.1)
    exact .direct (t.bottom.trans (congrArg some g))
  exact t.above rfl z

theorem Cap.owner (q : Cap s x a) (p : Cap s x c) : a = c :=
  Option.some.inj (q.fires.1.symm.trans p.fires.1)

theorem Cap.anchor (q : Cap s x a) (t : ht s a = 0) : BaseCap s a x :=
  q.base (by rw [q.tall,t])

theorem Shape.lift (q : Shape s) (h : Hit s 1 0 a) : Cap s (last s) a := by
  have l := lt_last (left_of_hit h)
  rcases q.tip _ (by omega : last s < s.values.length) with e|⟨c,g⟩
  · have p := badAt_value_gt_one h
    change 1 < top s (last s) at p
    omega
  exact (Option.some.inj (g.fires.1.symm.trans h.1)) ▸ g

theorem Shape.regular (q : Shape s) (h : Hit s 0 k c) : top s c = 1 ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl|k
  · exact .inr rfl
  exact .inl (q.target _ _ _ k (by have := lt_last (cut_left h); omega) h.1)

theorem Shape.high (q : Shape s) (h : Hit s 0 k c) : ht s (last s) = k+1 := by
  have l := lt_last (cut_left h)
  rcases q.tip _ (by omega : last s < s.values.length) with e|⟨a,g⟩
  · have p : anc s k c (last s) := .direct h.1
    have r := (floor_le p).2
    have t := h.2
    have w : (rows (word s).row (k+1)).value (last s) = 1 := by
      change (rows (word s).row k).next.value (last s) = 1
      rw [Row.next_value,Row.difference,show (rows (word s).row k).forest.parent
        (last s) = some c from h.1]
      change (rows (word s).row k).value (last s) = (rows (word s).row k).value c + 1 at t
      rw [t]
      exact Nat.add_sub_cancel_left _ _
    rcases Nat.eq_or_lt_of_le r with e|u
    · exact e.symm
    obtain ⟨p,b⟩ := (level (word s) 0).parent_exists (k+1) _ u
    have i := (rows (word s).row (k+1)).parent_values (show (rows (word s).row (k+1)).forest.parent (last s) = some p from b)
    omega
  have v := h.search.symm.trans (Hit.search (show Hit s 1 0 a from g.fires))
  cases v

#print axioms Shape.high
#print axioms Shape.lift

end Seed

end OneY.WeakTR
