import OneYTruth.WeakTR.BudgetCopies

/-! Strict ordering of all lower terminal charges by the origin, including the head at a raised boundary. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem budget_iff (d : Origin s i a x) :
    budget s i a x y = 2*a + if x = a ∧ top s y = 2 then 1 else 0 := by
  simp [budget,d.1]

theorem budget_plain (v : top s y = 1) :
    budget s i a x y = 2*a := by simp [budget,v]

theorem budget_terminal (h : Hit s 0 k c) (d : Shape s) : top s (last s) = 1 := by
  have t := cut_left h
  have e : last s < s.values.length := by unfold last at *;omega
  rcases d.tip (last s) e with z|⟨a,p⟩
  · exact z
  have r := h.search.symm.trans (Hit.search (show Hit s 1 0 a from p.fires))
  cases r

theorem budget_compare (p : CostRoot s i a x y) (q : CostRoot s j b z y) (r : i < j) :
    budget s i a x y < budget s j b z y := budget_strict (p.price q r).1

theorem budget_new_top (h : Hot s c H p) (l : b+1 ≤ N) :
    budget (expand s N) (H+b) (h.root b) (h.root b) (h.root (b+1)) = 2*h.root b ∧
    ∀ i a x, CostRoot (expand s N) i a x (h.root (b+1)) →
       budget (expand s N) i a x (h.root (b+1)) < 2*h.root b + 1 := by
  have t : top (expand s N) (h.root (b+1)) = 1 := (h.tip l h.lt).trans h.head
  refine ⟨budget_plain t,?_⟩
  intro i a x q
  rw [budget_plain t]
  rcases h.bank_all l i a x q with e|e <;> omega

#print axioms budget_new_top

end Seed

end OneY.WeakTR
