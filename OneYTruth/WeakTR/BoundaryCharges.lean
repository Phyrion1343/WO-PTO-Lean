import OneYTruth.WeakTR.SubtreeStep

/-! At each ordinary leg the least of two auxiliary positions attached to the origin is affordable. A terminal extraction also funds the second position. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ}
def budget (s : ZeroY.Expr) (r a x y : ℕ) : ℕ :=
  2*a + if x = a ∧ top s y = 2 ∧ ht s a = r then 1 else 0

theorem budget_low : 2*a ≤ budget s r a x y := Nat.le_add_right _ _
theorem budget_high : budget s r a x y ≤ 2*a + 1 := by
  unfold budget
  split <;> omega

theorem budget_strict (k : a < b) : budget s i a x y < budget u j b w z := by
  have l := budget_high (s:=s) (r:=i) (a:=a) (x:=x) (y:=y)
  have g := budget_low (s:=u) (r:=j) (a:=b) (x:=w) (y:=z)
  omega

theorem CostRoot.below_sender (p : CostRoot s i a x y) :
    budget s i a x y < 2*x+2 := by
  have t := budget_high (s:=s) (r:=i) (a:=a) (x:=x) (y:=y)
  have u := p.valid.1
  omega

theorem cold_budget (h : Hit s 0 k c) :
    ∃ b, CostRoot s k b c (last s) ∧
      ∀ i a x, i < k → CostRoot s i a x (last s) →
      budget s i a x (last s) < budget s k b c (last s) := by
  obtain ⟨b,p,q⟩ := CostRoot.terminal h
  exact ⟨b,p,fun i a x l t => budget_strict (q i a x l t).1⟩

theorem heat_budget (h : Hit s 1 0 c) (d : Shape s) :
    budget s (ht s c) c c (last s) = 2*c+1 ∧
      ∀ i a x, CostRoot s i a x (last s) →
      2*a < budget s (ht s c) c c (last s) := by
  have g := (d.lift h).profile.2.1
  have e : budget s (ht s c) c c (last s) = 2*c+1 := by simp only [budget,g,and_self,if_true]
  rw [e]
  refine ⟨rfl,?_⟩
  intro i a x t
  rcases (CostRoot.hot h d).2 i a x t with p|p <;> omega

#print axioms cold_budget
#print axioms heat_budget

end Seed

end OneY.WeakTR
