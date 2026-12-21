import OneYTruth.WeakTR.BottomCost

/-! All positive-row cuts and all bottom-row cuts away from a paid second chip preserve or reduce the visible inventory. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem price_earlier (l : z ≤ y) (t : top s z = 1) :
    priceIndex s a y ≤ priceIndex s a z := by
  apply Finset.sup_le
  intro x p
  obtain ⟨v,d⟩ := visible_iff.mp p
  exact visible_le v (d.earlier l t)

theorem price_cold (d : Shape s) (h : Hit s 0 k c)
    (g : y < last s) (u : a ≤ y) (l : b ≤ N) (t : top s y = 1)
    (no : k = 0 → ¬Splits s c) :
    priceIndex (expand s N) (column h b a) (column h b y) ≤ priceIndex s a y := by
  rcases Nat.eq_zero_or_pos k with rfl|w
  · by_contra! p
    obtain ⟨z,e,f,_⟩ := price_obstruction d h g u l t p
    exact no rfl ⟨a,z,e.1,f⟩
  exact (Roll.cold d h w N).price_le g u l

theorem price_low (d : Shape s) (h : Hit s 0 k c) (r : i < k)
    (v : anc s i y (last s)) (u : c ≤ y)
    (l : b ≤ N) (t : top s y = 1) (p : Origin s i a y) :
    priceIndex (expand s N) a (column h b y) ≤ priceIndex s a c := by
  have z := (p.edge v le_rfl).early h r
  have e := (d.regular h).resolve_right (by omega)
  have q := price_cold d h v.lt (z.le.trans u) l t (by omega)
  rw [Cold.fixed h z] at q
  exact q.trans (price_earlier u e)

#print axioms price_cold
#print axioms price_low

end Seed

end OneY.WeakTR
