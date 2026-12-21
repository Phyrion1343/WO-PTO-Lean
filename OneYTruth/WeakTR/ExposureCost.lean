import OneYTruth.WeakTR.ChipStock

/-! The maximal number of outstanding children at a visible first chip. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ} {h : Hit s K k c} (roll : Roll h N)
include roll

noncomputable def exposedList (s : ZeroY.Expr) (a y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range s.values.length).filter (Exposed s a y)

noncomputable def priceIndex (s : ZeroY.Expr) (a y : ℕ) :=
  (exposedList s a y).sup fun x => (children s a x).card + 1

omit roll in
theorem visible_iff : x ∈ exposedList s a y ↔ x < s.values.length ∧ Exposed s a y x := by
  classical
  simp [exposedList]

omit roll in
theorem visible_le (v : x < s.values.length) (p : Exposed s a y x) :
    (children s a x).card + 1 ≤ priceIndex s a y :=
  Finset.le_sup (f := fun x => (children s a x).card + 1) (visible_iff.mpr ⟨v,p⟩)

theorem Roll.price_le (g : y < last s) (u : a ≤ y) (l : b ≤ N) :
    priceIndex (expand s N) (column h b a) (column h b y) ≤ priceIndex s a y := by
  apply Finset.sup_le
  intro x m
  obtain ⟨v,t⟩ := visible_iff.mp m
  obtain ⟨z,w,p,rfl⟩ := roll.exposed v g u l t
  exact (Nat.succ_le_succ (roll.stock_le p.1 w)).trans
    (visible_le (w.trans_le (Nat.sub_le _ _)) p)

#print axioms Roll.price_le

end Seed

end OneY.WeakTR
