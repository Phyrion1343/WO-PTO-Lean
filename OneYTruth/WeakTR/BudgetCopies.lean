import OneYTruth.WeakTR.BoundaryCharges

/-! A transported leg needs the upper auxiliary position precisely when the old leg did. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem cold_charge (h : Hit s 0 k c) (l : b ≤ N) (v : y < last s)
    (p : CostRoot s i a x y) :
    budget (expand s N) i (column h b a) (column h b x) (column h b y) =
    2*(column h b a)+(budget s i a x y - 2*a) := by
  have q : ht (expand s N) (column h b a) = i := (p.cold h l v).1.1
  have k : column h b x = column h b a ↔ x = a := (Cold.mono h b).injective.eq_iff
  simp only [budget,q,p.1.1,(Cold.profile h l v).2,k,Nat.add_sub_cancel_left]

theorem lower_charge (h : Hot s c H p) (d : Ground s) (l : b+1 ≤ N) (v : x < last s)
    (q : top s x = 1) (k : c ≤ x) :
    priceIndex (expand s N) (h.root b) (h.atCol (b+1) x) < priceIndex s c x ∧
    budget (expand s N) (H+b) (h.root b) (h.root b) (h.root (b+1)) = 2*h.root b := by
  refine ⟨h.exposure d v k l q (Nat.lt_succ_self b),?_⟩
  have t : top (expand s N) (h.root (b+1)) = 1 := (h.tip l h.lt).trans h.head
  simp [budget,t]

#print axioms cold_charge
#print axioms lower_charge

end Seed

end OneY.WeakTR
