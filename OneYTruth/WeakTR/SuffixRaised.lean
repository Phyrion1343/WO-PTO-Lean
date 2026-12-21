import OneYTruth.WeakTR.SuffixLift

/-! Positive lifts of any size preserve the entire shifted suffix. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem SameTail.raised (p₀ : SameTail s u a b) (h : Hot s c H p)
    (q : Hot u (c+b) H k) (l : a ≤ c) (N : ℕ) :
    SameTail (expand s N) (expand u N) a b := by
  have t := h.lt
  have e := p₀.end_eq (l.trans t.le) (by unfold last at *;omega)
  refine ⟨by rw [h.hit.width];unfold last at *;omega,p₀.after_width h.hit q.hit l N,?_⟩
  intro x v w
  obtain ⟨j,y,r,z,rfl⟩ := old_column h.hit w
  have m := (col_bound h.hit l j y).mp v
  have f : y < s.values.length := z.trans_le (Nat.sub_le _ _)
  have g : y+b < last u := by omega
  rw [← p₀.column_eq h.hit q.hit l]
  have d : ht (expand u N) (q.atCol j (y+b)) = ht (expand s N) (h.atCol j y) := by
    rw [h.height r z,q.height r g,p₀.height m f]
    simp only [p₀.cone h q l f]
  have d' : top (expand u N) (q.atCol j (y+b)) = top (expand s N) (h.atCol j y) := by
    rw [h.tip r z,q.tip r g,p₀.tip m f]
  exact Prod.ext d (Prod.ext d' (funext (p₀.hot_parent h q l m z r)))

#print axioms SameTail.raised

end Seed

end OneY.WeakTR
