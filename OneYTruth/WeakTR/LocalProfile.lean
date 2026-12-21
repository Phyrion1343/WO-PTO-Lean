import OneYTruth.WeakTR.LocalHistory

/-! For a subtree that ends before the exposed column, changing the suffix cannot change any local profile. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem shapeList_fixed (p : Fixes s u n) (k : m ≤ n) :
    shapeList s x m = shapeList u x m := by
  unfold shapeList
  apply List.map_congr_left
  intro y v
  have z := List.mem_range.mp v
  have l : x+y < n := by omega
  have e : ht s (x+y) = ht u (x+y) := p.height l
  have g : top s (x+y) = top u (x+y) := p.topValue l
  have b (j) : par s j (x+y) = par u j (x+y) := ((p.rows j).2 _ l)
  simp only [signatureAt,e,g,b]

theorem EndBelow.cut (p : EndBelow s x n) (r : n < last s) (t : last s ≤ (expand s N).values.length) :
    EndBelow (expand s N) x n ∧ shapeList (expand s N) x n = shapeList s x n := by
  have u := frozen s N
  refine ⟨⟨p.1,r.le.trans t,fun y a b => (keep_anc u (b.trans r)).mp (p.2.2.1 y a b),?_⟩,
    (shapeList_fixed u r.le).symm⟩
  intro y a b g
  have q : anc (expand s N) 0 x n := by
    rcases a.eq_or_lt with rfl|v
    · exact g
    exact between g p.1 v
  exact p.2.2.2 n le_rfl (r.trans_le (Nat.sub_le _ _)) ((keep_anc u r).mpr q)

#print axioms EndBelow.cut

end Seed

end OneY.WeakTR
