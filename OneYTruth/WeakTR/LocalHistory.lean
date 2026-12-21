import OneYTruth.WeakTR.LineageErase

/-! A split replaces one node of the local history tree by copies of the exact deletion successor. Labels can be read in any strict order. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

abbrev Profile := List (ℕ × ℕ × (ℕ → Option ℕ))

def EraseStep (p q : Profile) := q.length + 1 = p.length ∧ q = p.take q.length

theorem Second.eraseStep (h : Hit s 0 0 c) (q : Second s a x c) (t : Front s a x)
    (l : b ≤ N) :
    EraseStep (shapeList s c s.values.length)
      (shapeList (expand s N) (column h b c) (column h b (last s))) := by
  obtain ⟨v,w⟩ := q.lineage h t l
  refine ⟨w,?_⟩
  have t := cut_left h
  have e : (shapeList (expand s N) (column h b c) (column h b (last s))).length = last s-c := by
    simp only [shapeList,List.length_map,List.length_range] at w ⊢
    unfold last at *
    omega
  rw [e]
  exact v

variable {α : Type} {R : α → α → Prop}

def RanksErase (R : α → α → Prop) (F : Profile → α) :=
  ∀ p q, EraseStep p q → R (F q) (F p)

theorem Second.grade (h : Hit s 0 0 c) (q : Second s a x c) (t : Front s a x)
    (l : b ≤ N) {F : Profile → α} (r : RanksErase R F) :
    R (F (shapeList (expand s N) (column h b c) (column h b (last s))))
      (F (shapeList s c s.values.length)) :=
  r _ _ (q.eraseStep h t l)

theorem length_grade : RanksErase (α:=ℕ) (· < ·) List.length := by
  intro p q e
  exact e.1 ▸ Nat.lt_succ_self q.length

#print axioms Second.grade
#print axioms length_grade

end Seed

end OneY.WeakTR
