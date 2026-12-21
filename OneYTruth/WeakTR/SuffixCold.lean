import OneYTruth.WeakTR.SuffixParents

/-! Ordinary internal cuts preserve the complete suffix correspondence for arbitrary copy counts. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem SameTail.ordinary (p₀ : SameTail s u a b) (h : Hit s 0 k c)
    (q : Hit u 0 k (c+b)) (l : a ≤ c) (N : ℕ) :
    SameTail (expand s N) (expand u N) a b := by
  have t := cut_left h
  have e := p₀.end_eq (l.trans t.le) (by unfold last at *;omega)
  refine ⟨by rw [h.width];unfold last at *;omega,p₀.after_width h q l N,?_⟩
  intro x v w
  obtain ⟨j,y,r,z,rfl⟩ := old_column h w
  have m := (col_bound h l j y).mp v
  have f : y < s.values.length := z.trans_le (Nat.sub_le _ _)
  have g : y+b < last u := by omega
  rw [← p₀.column_eq h q l]
  unfold signatureAt
  rw [(Cold.profile h r z).1,(Cold.profile h r z).2,(Cold.profile q r g).1,
    (Cold.profile q r g).2,p₀.height m f,p₀.tip m f]
  exact congrArg (fun k => (ht s y,top s y,k)) (funext (p₀.cold_parent h q l m z r))

#print axioms SameTail.ordinary

end Seed

end OneY.WeakTR
