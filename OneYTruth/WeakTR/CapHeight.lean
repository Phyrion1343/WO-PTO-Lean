import OneYTruth.WeakTR.VirtualBounds

/-! A present chip can only be used as a bottom target. Its owner controls every positive leg, even after ordinary copying. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.profile (d : Cap s x a) :
    ht s x = ht s a + 1 ∧ top s x = 2 ∧
    ∀ i, 0 < i → i ≤ ht s a → par s i x = some a := by
  obtain ⟨_,_,k,_⟩ := d
  exact ⟨k.ht,k.top,fun i l v => k.inner i l (v.trans_lt (Nat.lt_succ_self _))⟩

theorem Cap.bottom (d : Cap s x a) :
    par s 0 x = some a ∨
    ∃ y, par s 0 x = some y ∧ Cap s y a ∧ par s 0 y = some a ∧ 0 < ht s a := by
  obtain ⟨e,p,t,rfl|⟨k,v⟩⟩ := d
  · exact .inl t.bottom
  exact .inr ⟨p,t.bottom,⟨e,a,v,.inl rfl⟩,v.bottom,k⟩

theorem Cap.not_target (d : Cap s x a) (q : Shape s) (v : y < s.values.length)
    (t : anc s i x y) : i = 0 := by
  by_contra z
  have r : 0 < i := Nat.pos_of_ne_zero z
  have p : ∀ y, y < s.values.length → anc s i x y → top s x = 1 := by
    intro y l b
    induction b with
    | direct e => exact q.target _ _ _ r l e
    | step _ e ih => exact ih ((show anc s i _ _ from .direct e).lt.trans l)
  exact (by decide : (2:ℕ) ≠ 1) (d.profile.2.1.symm.trans (p _ v t))

#print axioms Cap.not_target

end Seed

end OneY.WeakTR
