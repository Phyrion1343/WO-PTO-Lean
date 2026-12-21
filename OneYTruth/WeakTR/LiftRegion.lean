import OneYTruth.WeakTR.LiftCold

/-! On an internal extraction cone every column has the same mark as the owner. Both diagrams use the identical cone. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

variable {L M : ℕ}

theorem membership (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : y < s.values.length) :
    q.ctx.InCone (y+b) ↔ h.ctx.InCone y := by
  rw [q.cone_iff,h.cone_iff,Nat.add_left_inj,d.cone_iff l v]

theorem region (h : Hot s c L p) (l : a ≤ c) (v : y < s.values.length)
    (w : h.ctx.InCone y) : marked s u b c ↔ marked s u b y := by
  rcases h.cone_iff.mp w with rfl|t
  · rfl
  exact d.same l v t

theorem hot_size (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) :
    top (expand u N) (h.atCol j y+b) = top (expand s N) (h.atCol j y) ∧
    ht (expand s N) (h.atCol j y) ≤ ht (expand u N) (h.atCol j y+b) ∧
    (marked (expand s N) (expand u N) b (h.atCol j y) ↔ marked s u b y) ∧
    (marked s u b y → H ≤ ht (expand s N) (h.atCol j y) ∧
      ht (expand u N) (h.atCol j y+b) = ht (expand s N) (h.atCol j y)+1) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := d.end_eq e
  have z : y+b < last u := by omega
  have f : q.atCol j (y+b) = h.atCol j y+b := d.column_eq h.hit q.hit l j y
  have m := d.rise _ v (w.trans e)
  unfold marked
  rw [← f,h.tip r w,q.tip r z,d.tip y v (w.trans e),h.height r w,q.height r z]
  simp only [d.membership h q l (w.trans e),true_and]
  split <;> rcases m with m|m <;> omega

theorem hot_mark (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) :
    marked (expand s N) (expand u N) b (h.atCol j y) ↔ marked s u b y :=
  (d.hot_size h q l v w r).2.2.1

theorem hot_level (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) :
    levelAt (expand s N) (expand u N) b H (h.atCol j y) = levelAt s u b H y := by
  funext i
  have t := d.hot_mark h q l v w r
  unfold marked at t
  simp only [levelAt,t]

#print axioms hot_size
#print axioms hot_level
end Paired

end Seed

end OneY.WeakTR
