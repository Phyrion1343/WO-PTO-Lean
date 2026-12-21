import OneYTruth.WeakTR.EqualSeam

/-! A change of row at a first column separates low ordinary charges from the unique maximal positive charge. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def CostRoot (s : ZeroY.Expr) (i a x y : ℕ) := Origin s i a x ∧ anc s i x y

theorem CostRoot.valid (g : CostRoot s i a x y) : a ≤ x ∧ x < y ∧ Origin s i a y :=
  ⟨g.1.2.elim (fun e => e.le) (fun t => t.lt.le),g.2.lt,g.1.edge g.2 le_rfl⟩

theorem CostRoot.coherent (g : CostRoot s i a x z) (t : anc s j y z) (v : i ≤ j) :
    Origin s i a y := g.valid.2.2.back t v

theorem CostRoot.price (g : CostRoot s i a x y) (w : CostRoot s j b z y) (h : i < j) :
    a < b ∧ full s a b := g.valid.2.2.nested w.valid.2.2 h

theorem CostRoot.terminal (h : Hit s 0 k c) : ∃ b, CostRoot s k b c (last s) ∧
    ∀ i a x, i < k → CostRoot s i a x (last s) → a < b ∧ full s a b ∧ Origin s i a c := by
  have t : anc s k c (last s) := .direct h.1
  obtain ⟨b,g⟩ := Origin.exists_at (floor_le t).1
  exact ⟨b,⟨g,t⟩,fun _ _ _ k u => Origin.ordinary_price h g u.2 k u.1⟩

theorem CostRoot.hot (h : Hit s 1 0 c) (d : Shape s) :
    CostRoot s (ht s c) c c (last s) ∧
    ∀ i a x, CostRoot s i a x (last s) → a < c ∧ full s a c ∧ Origin s i a c ∨
       a = c ∧ x = c ∧ i = ht s c := by
  refine ⟨⟨.self _ _,?_⟩,fun _ _ _ t => hot_price h d t.1 t.2⟩
  obtain ⟨_,z,k,e⟩ := d.lift h
  rcases Nat.eq_zero_or_pos (ht s c) with g|g
  · obtain rfl := e.resolve_right (by intro w; omega)
    rw [g]
    exact .direct k.bottom
  exact .direct (k.inner _ g (Nat.lt_succ_self _))

#print axioms CostRoot.hot
#print axioms CostRoot.terminal

end Seed

end OneY.WeakTR
