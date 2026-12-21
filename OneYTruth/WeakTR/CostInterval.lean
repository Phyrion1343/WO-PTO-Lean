import OneYTruth.WeakTR.CostSpine

/-! When an edge can be used at a lower position its root is read from the previous root chain. Only comparisons along one chain are required. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem CostRoot.compare (p : CostRoot s i a x y) (q : CostRoot s j b z y) :
    (i < j ∧ full s a b) ∨ (i = j ∧ a = b) ∨ (j < i ∧ full s b a) := by
  rcases lt_trichotomy i j with l|rfl|l
  · exact .inl ⟨l,(p.price q l).2⟩
  · exact .inr (.inl ⟨rfl,p.valid.2.2.unique q.valid.2.2⟩)
  exact .inr (.inr ⟨l,(q.price p l).2⟩)

theorem CostRoot.lower (p : CostRoot s i a x y) (q : j < i) :
    ∃ b, CostRoot s j b x y ∧ full s b a := by
  obtain ⟨b,g⟩ := Origin.exists_at (q.le.trans (floor_le p.2).1)
  have l : CostRoot s j b x y := ⟨g,down p.2 q.le⟩
  exact ⟨b,l,(l.price p q).2⟩

theorem CostRoot.cold (g : CostRoot s i a x y) (h : Hit s 0 k c) (v : b ≤ N)
    (l : y < last s) :
    CostRoot (expand s N) i (column h b a) (column h b x) (column h b y) := by
  refine ⟨g.1.cold h v (g.2.lt.trans l),?_⟩
  exact Cold.link h g.2 v l

theorem CostRoot.cross (h : Hit s 0 k c) (l : j ≤ N) (t : b < j)
    (v : CostRoot s i a x (last s)) (r : i < k) :
    CostRoot (expand s N) i a (column h b x) (column h j c) := by
  have l₀ : b ≤ N := t.le.trans l
  refine ⟨v.1.fixed v.2.lt v.2 h r l₀,?_⟩
  have e : anc (expand s N) i (column h b x) (column h (b+1) c) := by
    rw [Cold.next]
    exact (Cold.path h l₀ (.inr ⟨rfl,t.trans_le l,r⟩)).mpr v.2
  rcases Nat.eq_or_lt_of_le (show b+1 ≤ j from t) with rfl|p
  · exact e
  exact e.trans (Cold.span h r p l)

#print axioms CostRoot.cross

end Seed

end OneY.WeakTR
