import OneYTruth.WeakTR.StrictCut

/-! The first column of the later copy inherits every lower charge from the earlier head. The inserted top is the earlier head itself. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Hot.bank_leg (d : Hot s c H p) (v : b+1 ≤ N) (w : i < H+b) :
    ∃ a, a < d.root b ∧ Origin (expand s N) i a (d.root b) ∧
      CostRoot (expand s N) i a (d.root b) (d.root (b+1)) := by
  have t : i < ht (expand s N) (d.root b) := by
    rw [d.root_height (Nat.le_of_succ_le v)]
    exact w
  obtain ⟨a,h⟩ := Origin.exists_at t.le
  have k := d.span (Nat.lt_succ_self b) v
  exact ⟨a,h.lt t,h,h,down k t.le⟩

theorem Hot.bank_top (d : Hot s c H p) (v : b+1 ≤ N) :
    CostRoot (expand s N) (H+b) (d.root b) (d.root b) (d.root (b+1)) := by
  have t := d.root_height (Nat.le_of_succ_le v)
  rw [← t]
  exact ⟨.self _ _,d.span (Nat.lt_succ_self b) v⟩

theorem Hot.bank_all (d : Hot s c H p) (v : b+1 ≤ N) :
    ∀ i a x, CostRoot (expand s N) i a x (d.root (b+1)) →
      a < d.root b ∧ full (expand s N) a (d.root b) ∨
      (a = d.root b ∧ x = d.root b ∧ i = H+b) := by
  intro i a x r
  have k := d.bank_top v
  have t := (floor_le r.2).2
  rw [d.root_height v] at t
  rcases (show i ≤ H+b by omega).eq_or_lt with rfl|l
  · right
    have e := r.valid.2.2.unique k.valid.2.2
    subst a
    have lt := r.valid.1
    refine ⟨rfl,?_,rfl⟩
    by_contra z
    have q := (d.seam v).inner (H+b) (by have := d.pos; omega) (by omega)
    rcases ZeroY.Forest.ancestor_eq_or_below_parent q (ParentForest.ancestor_to_zeroY r.2) with w|w
    · exact z w
    exact lt.not_gt (ZeroY.Forest.ancestor_lt (band (expand s N) 0 (H+b)).forest.parent_left w)
  exact .inl (r.price k l)

#print axioms Hot.bank_all

end Seed

end OneY.WeakTR
