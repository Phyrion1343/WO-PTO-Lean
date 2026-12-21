import OneYTruth.WeakTR.TipShape

/-! Literal certificate for the twelve columns of the proposed ordinal. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem initial_shape : Shape theta := by
  constructor
  · intro x l
    change x < 12 at l
    have d : ∀ i : Fin 12, top theta i.val = 1 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5 ∨
        i.val = 8 ∨ i.val = 9 := by decide +kernel
    have q : top theta x = 1 ∨ x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 8 ∨ x = 9 := d ⟨x,l⟩
    have a : Chip theta 4 (ht theta 3+1) 2 3 3 := by
      refine ⟨rfl,rfl,rfl,?_⟩
      intro r i j
      change r < 2 at j
      obtain rfl : r = 1 := by omega
      rfl
    have b : Chip theta 8 (ht theta 7+1) 2 7 7 := by
      refine ⟨rfl,rfl,rfl,?_⟩
      intro r i j
      change r < 3 at j
      rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl <;> rfl
    rcases q with e|rfl|rfl|rfl|rfl|rfl
    · exact .inl e
    · refine .inr ⟨0,rfl,0,⟨rfl,rfl,rfl,?_⟩,.inl rfl⟩
      intro r i j
      change r < 1 at j
      omega
    · exact .inr ⟨3,rfl,3,a,.inl rfl⟩
    · refine .inr ⟨3,rfl,4,⟨rfl,rfl,rfl,?_⟩,.inr ⟨by decide +kernel,a⟩⟩
      intro r i j
      change r < 2 at j
      obtain rfl : r = 1 := by omega
      rfl
    · exact .inr ⟨7,rfl,7,b,.inl rfl⟩
    · refine .inr ⟨7,rfl,8,⟨rfl,rfl,rfl,?_⟩,.inr ⟨by decide +kernel,b⟩⟩
      intro r i j
      change r < 3 at j
      rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl <;> rfl
  intro i x y p l r
  change x < 12 at l
  have d : ∀ x : Fin 12, ∀ i : Fin 4, 0 < i.val →
      ((par theta i.val x.val).map (top theta)).getD 1 = 1 := by decide +kernel
  have q : ∀ x : Fin 12, ht theta x.val ≤ 3 := by decide +kernel
  have u : ht theta x ≤ 3 := q ⟨x,l⟩
  have h := floor_le (show anc theta i y x from .direct r)
  have t : ((par theta i x).map (top theta)).getD 1 = 1 := d ⟨x,l⟩ ⟨i,by omega⟩ p
  rw [r] at t
  exact t

#print axioms initial_shape

end Seed

end OneY.WeakTR
