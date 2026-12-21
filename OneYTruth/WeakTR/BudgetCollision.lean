import OneYTruth.WeakTR.BudgetOrder

/-! Obstruction to using slot numbers alone as prices. The origin at a hot seam moves right even though its visible weight drops. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Hot.rising (h : Hot s a H p) (v : b+1 ≤ N) :
    2*h.root b+1 < 2*h.root (b+1) := by
  have z : h.root b < h.root (b+1) := (h.span (Nat.lt_succ_self b) v).lt
  omega

theorem Hot.comparison (h : Hot s a H p) (d : Ground s) (v : b+1 ≤ N) :
    (budget (expand s N) (H+b) (h.root b) (h.root b) (h.root (b+1)) < 2*h.root b+1) ∧
    (2*h.root b+1 < 2*h.root (b+1)) ∧
    (priceIndex (expand s N) (h.root b) (h.root (b+1)) < priceIndex s a a) :=
  ⟨(budget_new_top h v).2 _ _ _ (h.bank_top v),h.rising v,
    h.exposure d h.lt le_rfl v h.head (Nat.lt_succ_self b)⟩

#print axioms Hot.comparison

end Seed

end OneY.WeakTR
