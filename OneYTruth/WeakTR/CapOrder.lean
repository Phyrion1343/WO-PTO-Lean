import OneYTruth.WeakTR.CapInterval

/-! Order the competing chip positions in a single bottom tree. Later siblings do not become ancestors of the next copy. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.next_owner (d : Cap s x a) (e : Cap s y b)
    (w : anc s 0 x y) :
    a = b ∨ x < b ∧ anc s 0 x b := by
  rcases lt_trichotomy b x with t|rfl|t
  · exact .inl (d.owner (e.barrier w t).1)
  · exact ((by decide : (2:ℕ) ≠ 1) (d.profile.2.1.symm.trans e.1)).elim
  exact .inr ⟨t,between w t e.spine.lt⟩

theorem Cap.companion (d : Cap s x a) (e : Cap s y a) (w : anc s 0 x y) :
    par s 0 x = some a ∧ par s 0 y = some x :=
  (e.barrier w d.spine.lt).2

theorem Cap.no_three (d : Cap s x a) (e : Cap s y a) (l : Cap s z a)
    (w : anc s 0 x y) (r : anc s 0 y z) : False := by
  have h := (d.companion e w).2
  have g := (e.companion l r).1
  exact d.spine.lt.ne (Option.some.inj (g.symm.trans h))

theorem Cap.other (d : Cap s x a) (g : par s 0 y = some a)
    : ¬ anc s 0 x y :=
  fun k => no_through g d.spine.lt k

theorem Cap.last_pair (d : Cap s (last s) a) (f : par s 0 (last s) = some x)
    (l : x ≠ a) : Cap s x a ∧ par s 0 x = some a ∧ 0 < ht s a ∧
      ∀ z, x < z → z < last s → anc s 0 x z := by
  rcases d.bottom with g|⟨y,g,h,j,t⟩
  · exact (l (Option.some.inj (f.symm.trans g))).elim
  obtain rfl := Option.some.inj (f.symm.trans g)
  exact ⟨h,j,t,fun _ u v => between (.direct f) u v⟩

#print axioms Cap.last_pair
#print axioms Cap.no_three

end Seed

end OneY.WeakTR
