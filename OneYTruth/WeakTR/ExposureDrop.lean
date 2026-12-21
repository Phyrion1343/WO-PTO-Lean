import OneYTruth.WeakTR.ExposureCost

/-! Strict loss of exposed weight behind the hot seam, for every earlier sender with top one. -/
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

omit roll in
theorem Cap.price_pos (d : Cap s (last s) a) (v : y < last s) (t : top s y = 1) :
    0 < priceIndex s a y := by
  have e : ∃ x, x < s.values.length ∧ Exposed s a y x := by
    rcases d.last_exposed t v with f|⟨x,p,l,_⟩
    · exact ⟨last s,by unfold last at *; omega,f⟩
    exact ⟨_,(show anc s 0 x (last s) from .direct l).lt.trans_le (Nat.sub_le _ _),p⟩
  obtain ⟨x,u,p⟩ := e
  exact lt_of_lt_of_le (Nat.succ_pos _) (visible_le u p)

theorem Roll.price_lt (d : Cap s (last s) c)
    (len : y < (expand s N).values.length) (z : column h b (last s) ≤ y)
    (v : i < last s) (t : top s i = 1) :
    priceIndex (expand s N) (column h b c) y < priceIndex s c i := by
  have e := d.price_pos v t
  rw [← Nat.le_sub_one_iff_lt e,priceIndex]
  apply Finset.sup_le
  intro x m
  obtain ⟨w,p⟩ := visible_iff.mp m
  obtain ⟨j,g,f,u,rfl⟩ := roll.across w d len z p
  have q : Exposed s c i j := Front.exposed_chain v t f (.direct u)
  have r := roll.stock_lt (b:=b) f g ⟨d,u⟩
  exact Nat.le_sub_one_of_lt ((Nat.succ_lt_succ r).trans_le
    (visible_le (g.trans_le (Nat.sub_le _ _)) q))

#print axioms Roll.price_lt

end Seed

end OneY.WeakTR
