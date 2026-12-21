import OneYTruth.WeakTR.RaisedPrice

/-! Real parents of a newly inserted first column at an ordinary payment, together with their common root and strict price comparison. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem ordinary_seam (h : Hit s 0 k c) (l : b+1 ≤ N)
    (r : i < k) (e : par (expand s N) i (column h (b+1) c) = some x)
    (p : Origin s k z c) :
    ∃ a y, par s i (last s) = some y ∧ x = column h b y ∧
      Origin s i a y ∧ Origin s i a c ∧ a < z ∧ full s a z ∧
      Origin (expand s N) i a x ∧ Origin (expand s N) i a (column h (b+1) c) := by
  have v := cut_left h
  have w : column h (b+1) c < (expand s N).values.length := by
    rw [Cold.next]
    exact Cold.reaches h l
  have eq : par (expand s N) i (column h (b+1) c) =
      (par s i (last s)).map (column h b) := by
    rw [Cold.next,Cold.move h v.le] at w ⊢
    exact (expandValues_parent_of_badRoot s.values s.legal N h.search 0 i w).trans
      (badAtTerminal_seam_parent_below _ h r b)
  obtain ⟨y,t,rfl⟩ := Option.map_eq_some_iff.mp (eq.symm.trans e)
  have q : anc s i y (last s) := .direct t
  obtain ⟨a,o⟩ := Origin.exists_at (floor_le q).1
  obtain ⟨f,g,j⟩ := Origin.ordinary_price h p q r o
  exact ⟨a,y,t,rfl,o,j,f,g,o.fixed q.lt q h r (by omega),
    j.fixed v (down (show anc s k c (last s) from .direct h.1) r.le) h r l⟩

#print axioms ordinary_seam

end Seed

end OneY.WeakTR
