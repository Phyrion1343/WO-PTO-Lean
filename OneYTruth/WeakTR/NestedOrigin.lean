import OneYTruth.WeakTR.SeamOrigin

/-! In a column the origins of successively higher rows occur in strictly increasing column order. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Origin

theorem nested (d : Origin s i x y) (e : Origin s j z y) (l : i < j) :
    x < z ∧ full s x z := by
  have t := d.earlier e l
  have v := t.lt (l.trans_eq e.1.symm)
  exact ⟨v,t.2.resolve_left v.ne⟩

theorem ordinary_price (h : Hit s 0 k c)
    (v : Origin s k z c) (w : anc s i x (last s)) (l : i < k)
    (q : Origin s i y x) :
    y < z ∧ full s y z ∧ Origin s i y c := by
  have a := (q.edge w le_rfl).back (show anc s k c (last s) from .direct h.1) l.le
  exact ⟨(a.nested v l).1,(a.nested v l).2,a⟩

theorem terminal (h : Hit s 0 k c) :
    ∃ q, Origin s k q c ∧ Origin s k q (last s) ∧
      ∀ i x y, i < k → anc s i x (last s) → Origin s i y x → y < q ∧ full s y q := by
  have t : anc s k c (last s) := .direct h.1
  obtain ⟨q,v⟩ := exists_at (floor_le t).1
  refine ⟨q,v,v.edge t le_rfl,?_⟩
  intro i x y l w d
  obtain ⟨b,e,_⟩ := ordinary_price h v w l d
  exact ⟨b,e⟩

#print axioms terminal
end Origin

end Seed

end OneY.WeakTR
