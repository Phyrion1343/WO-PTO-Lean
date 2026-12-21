import OneYTruth.WeakTR.GroundCold

/-! At height zero the entire paid interval consists of the owner and its direct children. All new positive legs go to the corresponding owner. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}


namespace Low
variable (h : Hit s 1 0 a) (t : BaseCap s a (last s))
abbrev ctx (h : Hit s 1 0 a) := badAtLowerContext (word s) h (show 0 < 1 by decide)

include h t

theorem rise : (ctx h).rise = 1 := by
  change ht s (last s) - ht s a = 1
  rw [t.zero,t.ht]

theorem head (l : b ≤ N) : ht (expand s N) (column h b a) = b ∧
    top (expand s N) (column h b a) = 1 := by
  have v := t.lt
  refine ⟨?_,(column_rows h l v 0 0 (fun _ => le_rfl)).1.trans t.head⟩
  have g : column h b a < (expand s N).values.length := by rw [h.width]; exact column_lt h l v
  refine (expandValues_height_of_badRoot s.values s.legal N h.search 0 g).trans ?_
  change (ctx h).height ((ctx h).coordinates.parentCopy b a) = _
  rw [(ctx h).height_parentCopy v.le,if_pos (show (ctx h).InCone a from (ctx h).root_inCone),rise h t,Nat.mul_one]
  exact (congrArg (·+b) t.zero).trans (Nat.zero_add _)

theorem inside (u : BaseCap s a x) : (ctx h).InCone x := by
  have f : (ctx h).floor = 0 := t.zero
  have v : ((ctx h).mountain.row (ctx h).floor).parent x = some a := by
    rw [f]; exact u.chip.bottom
  exact ⟨((ctx h).mountain.parent_source v).le,
    (((ctx h).mountain.row _).root_of_parent_some v).trans (ctx h).root_inCone.2⟩

theorem leg (u : BaseCap s a x) (v : x ≤ last s)
    (l : column h b x < (expand s N).values.length) (r : i ≤ b) :
    par (expand s N) i (column h b x) = some (column h b a) := by
  have f : (ctx h).floor = 0 := t.zero
  have q : ((ctx h).mountain.row (ctx h).floor).parent x = some a := by
    rw [f]; exact u.chip.bottom
  refine (expandValues_parent_of_badRoot s.values s.legal N h.search 0 i l).trans ?_
  change (ctx h).parent i ((ctx h).coordinates.parentCopy b x) = _
  rw [(ctx h).coordinates.parentCopy_bad b u.lt.le]
  change (ctx h).parent i ((ctx h).coordinates.encode x b) = _
  rw [(ctx h).parent_encode_reference u.lt v (inside h t u) b (by rw [f]; omega)
    (by rw [f,rise h t,Nat.mul_one]; omega),q,Option.map_some,
    show column h b a = a + b*(last s-a) from (cut h).parentCopy_bad b le_rfl]
  rfl

theorem child (u : BaseCap s a x) (v : x < last s) (l : b ≤ N) :
    Chip (expand s N) (column h b x) (b+1) 2 (column h b a) (column h b a) := by
  have g : column h b x < (expand s N).values.length := by rw [h.width]; exact column_lt h l v
  refine Chip.of_top ?_ ((column_rows h l v 0 0 (fun _ => le_rfl)).1.trans u.tip)
    (leg h t u v.le g (Nat.zero_le _)) (fun _ _ j => leg h t u v.le g (by omega))
  refine (expandValues_height_of_badRoot s.values s.legal N h.search 0 g).trans ?_
  change (ctx h).height ((ctx h).coordinates.parentCopy b x) = _
  rw [(ctx h).height_parentCopy v.le,if_pos (inside h t u),rise h t,Nat.mul_one]
  change ht s x+b = _
  rw [u.ht,Nat.add_comm]

theorem seam (l : b < N) :
    Chip (expand s N) (column h (b+1) a) (b+1) 1 (column h b a) (column h b a) := by
  have e : column h (b+1) a = column h b (last s) := by
    have := t.lt
    unfold column
    rw [(cut h).parentCopy_bad _ (le_refl a),(cut h).parentCopy_bad _ this.le,Nat.succ_mul]
    change a+(b*(last s-a)+(last s-a)) = last s + b*(last s-a)
    omega
  have g : column h b (last s) < (expand s N).values.length := by
    rw [← e,h.width]; exact column_lt h l t.lt
  obtain ⟨j,w⟩ := head h t (show b+1 ≤ N from l)
  refine Chip.of_top j w ?_ ?_ <;> rw [e]
  · exact leg h t t le_rfl g (Nat.zero_le _)
  exact fun _ _ r => leg h t t le_rfl g (by omega)

end Low
#print axioms Low.child
#print axioms Low.seam

end Seed

end OneY.WeakTR
