import OneYTruth.WeakTR.CapGuard

/-! Distinct copies of a point in the payment interval have disjoint addresses. Frozen owners cannot acquire additional companions. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ}
theorem in_batch (h : Hit s K k c) (t : c ≤ x) (v : x < last s) (b : ℕ) :
    column h b c ≤ column h b x ∧ column h b x < column h (b+1) c := by
  unfold column
  rw [(cut h).parentCopy_bad _ t,(cut h).parentCopy_bad _ (le_refl c),
    (cut h).parentCopy_bad _ (le_refl c)]
  change c+b*(last s-c) ≤ x+b*(last s-c) ∧ x+b*(last s-c) < c+(b+1)*(last s-c)
  rw [Nat.succ_mul]
  omega

theorem batch_before (h : Hit s K k c) (t : c ≤ x) (v : x < last s)
    (r : c ≤ y) (w : y < last s) (g : b < j) : column h b x < column h j y := by
  have e := (in_batch h t v b).2
  have p := (in_batch h r w j).1
  refine e.trans_le (le_trans ?_ p)
  unfold column
  rw [(cut h).parentCopy_bad _ (le_refl c),(cut h).parentCopy_bad _ (le_refl c)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ g) _

theorem same_batch (h : Hit s K k c) (t : c ≤ x) (v : x < last s)
    (r : c ≤ y) (w : y < last s) (g : column h b x = column h j y) :
    b = j ∧ x = y := by
  rcases lt_trichotomy b j with l|rfl|l
  · exact ((batch_before h t v r w l).ne g).elim
  · exact ⟨rfl,(show StrictMono (column h b) from fun _ _ k => RootIndexed.parentCopy_strict_mono _ _ k).injective g⟩
  exact ((batch_before h r w t v l).ne g.symm).elim

theorem frozen_family (h : Hit s K k c) (y₀ : column h b a = y)
    (r : c ≤ a ∨ x < c) (t : y < c) :
    y = a ∧ column h b x = x ∧ x < c := by
  have f : a < c := by
    by_contra! k
    rw [← y₀] at t
    unfold column at t
    rw [(cut h).parentCopy_bad _ k] at t
    omega
  have u := r.resolve_left f.not_ge
  exact ⟨y₀.symm.trans ((cut h).parentCopy_good b f),(cut h).parentCopy_good _ u,u⟩

#print axioms same_batch
#print axioms frozen_family

end Seed

end OneY.WeakTR
