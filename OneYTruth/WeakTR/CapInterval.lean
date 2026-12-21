import OneYTruth.WeakTR.CapHeight

/-! An interior cut separating a chip from its owner must pass through that same chip or through its companion. Neither is a positive target. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.barrier (d : Cap s x a) (h : anc s 0 c x) (l : a < c) :
    Cap s c a ∧ par s 0 c = some a ∧ par s 0 x = some c := by
  rcases d.bottom with e|⟨y,b,r,v,_⟩
  · exact (no_through e l h).elim
  rcases ZeroY.Forest.ancestor_eq_or_below_parent b
      (ParentForest.ancestor_to_zeroY h) with w|w
  · subst c; exact ⟨r,v,b⟩
  exact (no_through v l (ParentForest.ancestor_of_zeroY w)).elim

theorem Cap.interval (d : Cap s x a) (h : anc s 0 c y)
    (l : a < c) (t : c ≤ x) (g : x < y) : Cap s c a := by
  rcases t.eq_or_lt with rfl|u
  · exact d
  exact (d.barrier (between h u g) l).1

theorem Cap.complete (d : Cap s x a) (v : x < last s) (w : anc s 0 c (last s))
    (t : top s c = 1) : c ≤ a ∨ x < c := by
  by_contra! m
  exact (by decide : (2:ℕ) ≠ 1) ((d.interval w m.1 m.2 v).profile.2.1.symm.trans t)

theorem Cap.hot_cut (d : Cap s x a) (h : Hit s 1 0 c) (g : Shape s) (v : x < last s) :
    c ≤ a ∨ x < c :=
  d.complete v (down (g.lift h).spine (Nat.zero_le _)) (g.lift h).1

theorem Cap.cold_cut (d : Cap s x a) (h : Hit s 0 k c) (g : Shape s)
    (v : x < last s) (r : 0 < k) : c ≤ a ∨ x < c :=
  d.complete v (down (show anc s k c (last s) from .direct h.1) (Nat.zero_le _))
    ((g.regular h).resolve_right r.ne')

#print axioms Cap.hot_cut
#print axioms Cap.cold_cut

end Seed

end OneY.WeakTR
