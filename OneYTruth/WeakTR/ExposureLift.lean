import OneYTruth.WeakTR.ExposurePrices

/-! Every inserted row in the hot interval has a strictly lower exponent than the original row, including when intervals of successive copies overlap. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Hot.exposure (d : Ground s) (h : Hot s c H p)
    (v : y < last s) (u : c ≤ y) (l : b ≤ N) (t : top s y = 1) (z : i < b) :
    priceIndex (expand s N) (h.root i) (h.atCol b y) < priceIndex s c y := by
  have k : h.atCol b y < (expand s N).values.length := by
    rw [h.hit.width]; exact column_lt h.hit l v
  have j : column h.hit i (last s) ≤ h.atCol b y := by
    have q := h.lt
    unfold Hot.atCol column
    rw [(cut h.hit).parentCopy_bad _ q.le,(cut h.hit).parentCopy_bad _ u]
    change last s+i*(last s-c) ≤ y+b*(last s-c)
    have w := Nat.mul_le_mul_right (last s-c) z
    rw [Nat.succ_mul] at w
    omega
  exact (Roll.hot d h.hit N).price_lt (d.toShape.lift h.hit) k j v t

theorem Hot.lower_rows (d : Ground s) (h : Hot s c H p)
    (v : y < last s) (u : c ≤ y) (l : b ≤ N) (t : top s y = 1)
    (o : Origin (expand s N) i a (h.atCol b y)) :
    (∃ j z, Origin s j z y ∧ (i = j ∨ i = j+b) ∧ a = h.atCol b z ∧
      priceIndex (expand s N) a (h.atCol b y) ≤ priceIndex s z y) ∨
    (∃ j, j < b ∧ i = H+j ∧ a = h.root j ∧
      priceIndex (expand s N) a (h.atCol b y) < priceIndex s c y) := by
  have same (j z) (m : Origin s j z y) :
      priceIndex (expand s N) (h.atCol b z) (h.atCol b y) ≤ priceIndex s z y :=
    (Roll.hot d h.hit N).price_le v (m.2.elim (fun q => q.le) (fun q => q.lt.le)) l
  rcases h.read_origin l v o with ⟨z,w,_,rfl⟩|⟨_,j,k,rfl,rfl⟩|⟨_,j,z,_,w,rfl,rfl⟩
  · exact .inl ⟨i,z,w,.inl rfl,rfl,same _ _ w⟩
  · exact .inr ⟨j,k,rfl,rfl,h.exposure d v u l t k⟩
  exact .inl ⟨j,z,w,.inr rfl,rfl,same _ _ w⟩

#print axioms Hot.lower_rows

end Seed

end OneY.WeakTR
