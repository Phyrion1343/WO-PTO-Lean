import OneYTruth.WeakTR.StockBalance

/-! A necessary condition for increases seen at any copy of a sender after an ordinary paid step. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem price_growth (d : Shape s) (h : Hit s 0 k c)
    (g : y < last s) (u : a ≤ y) (l : b ≤ N) (t : top s y = 1)
    (r : priceIndex s a y < priceIndex (expand s N) (column h b a) (column h b y)) :
    k = 0 ∧ 0 < N ∧ ∃ z, Exposed s a y z ∧ Second s a z c ∧
      (children (expand s N) a z).card = (children s a z).card + N := by
  have e : k = 0 := by
    by_contra k₀
    exact r.not_ge (price_cold d h g u l t (fun k => (k₀ k).elim))
  subst k
  obtain ⟨z,m,q,_⟩ := price_obstruction d h g u l t r
  refine ⟨rfl,?_,z,m,q,q.balance d h m.1 N⟩
  by_contra! v
  have eq := Nat.eq_zero_of_le_zero v
  subst N
  have b₀ := Nat.eq_zero_of_le_zero l
  subst b
  rw [Cold.col_zero,Cold.col_zero] at r
  have w : (expand s 0).values.length ≤ last s := by rw [h.width,Nat.zero_mul,Nat.add_zero]
  exact r.not_ge (exposure_erase (frozen s 0) w (Nat.sub_le _ _) g)

theorem positive_sender (d : Shape s) (e : anc s i x y) (v : y < s.values.length)
    (p : 0 < i) : top s x = 1 := by
  rcases d.tip _ (e.lt.trans v) with a|⟨a,k⟩
  · exact a
  exact (p.ne' (k.not_target d v e)).elim

#print axioms price_growth

end Seed

end OneY.WeakTR
