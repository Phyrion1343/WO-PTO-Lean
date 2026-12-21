import OneYTruth.WeakTR.LiftTop

/-! Read the unique bad root directly from the terminal edge and top value. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem read_tip (d : Ground s) (v : last s < s.values.length)
    (w : ht s (last s) = i+1) (q : par s i (last s) = some x) :
    (top s (last s) = 1 ∧ Hit s 0 i x) ∨ (top s (last s) = 2 ∧ Hit s 1 0 x) := by
  rcases d.toShape.classify (List.length_pos_iff.mp (by omega)) with
      t|⟨j,c,h,_⟩|⟨c,H,p,h⟩|⟨c,_,_,g,h⟩
  · have e := down (show anc s i x (last s) from .direct q) (Nat.zero_le i)
    obtain ⟨y,t'⟩ := (level (word s) 0).parent_exists 0 (last s) (floor_le e).2
    rw [show par s 0 (last s) = some y from t'] at t
    contradiction
  · have j₀ := Nat.succ.inj (w.symm.trans (d.toShape.high h))
    subst j
    have c₀ : x = c := Option.some.inj (q.symm.trans h.1)
    subst x
    exact .inl ⟨budget_terminal h d.toShape,h⟩
  · have j₀ := Nat.succ.inj (w.symm.trans h.leaf.ht)
    subst i
    have c₀ := Option.some.inj (q.symm.trans (h.leaf.inner H h.pos (Nat.lt_succ_self _)))
    subst x
    exact .inr ⟨h.leaf.top,h.hit⟩
  have j₀ : i = 0 := Nat.succ.inj (w.symm.trans g.ht)
  subst i
  have c₀ := Option.some.inj (q.symm.trans g.bottom)
  subst x
  exact .inr ⟨g.top,h⟩

theorem Cap.edge (t : Cap s y c) :
    par s (ht s c) y = some c := by
  rcases Nat.eq_zero_or_pos (ht s c) with z|z
  · rw [z]
    exact (t.anchor z).chip.bottom
  exact t.profile.2.2 _ z le_rfl
#print axioms read_tip

end Seed

end OneY.WeakTR
