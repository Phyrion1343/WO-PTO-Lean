import OneYTruth.WeakTR.NoCrossing

/-! There is a unique end of each live bottom subtree. The local profile at that end has a definite value, independent of choices. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem extent_exists (v : x < s.values.length) : ∃ n, EndBelow s x n := by
  classical
  let P (i : ℕ) := x < i ∧ (i = s.values.length ∨ ¬anc s 0 x i)
  have h : ∃ n, P n := ⟨_,v,.inl rfl⟩
  let n := Nat.find h
  have e : P n := Nat.find_spec h
  have u : n ≤ s.values.length := Nat.find_min' h (show P s.values.length from ⟨v,.inl rfl⟩)
  refine ⟨n,e.1,u,?_,?_⟩
  · intro y l t
    by_contra w
    exact t.not_ge (Nat.find_min' h (show P y from ⟨l,.inr w⟩))
  intro y l k t
  have r := e.2.resolve_left ((l.trans_lt k).ne)
  rcases l.eq_or_lt with rfl|p
  · exact r t
  exact r (between t e.1 p)

noncomputable def extent (s : ZeroY.Expr) (x : ℕ) := by
  classical
  exact if h : x < s.values.length then (extent_exists h).choose else x

noncomputable def treeAt (s : ZeroY.Expr) (x : ℕ) := shapeList s x (extent s x)

theorem extent_live (v : x < s.values.length) : EndBelow s x (extent s x) := by
  rw [extent,dif_pos v]
  exact (extent_exists v).choose_spec

theorem EndBelow.tree (p : EndBelow s x n) : treeAt s x = shapeList s x n := by
  rw [treeAt,(extent_live (p.1.trans_le p.2.1)).unique p]

theorem Second.history (h : Hit s 0 0 c) (t : Front s a x)
    (q : Second s a x c) (l : b ≤ N) :
    EraseStep (treeAt s c) (treeAt (expand s N) (column h b c)) := by
  rw [(Second.end_old h).tree,(q.end_new h t l).tree]
  exact q.eraseStep h t l

#print axioms Second.history

end Seed

end OneY.WeakTR
