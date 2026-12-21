import ZeroY.Mountain.CommonChain
import OneYTruth.WeakTR.Leaves

/-! Equal adjacent entries share their entire positive-row profiles. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s : ZeroY.Expr} {x y h z p a : ℕ}

theorem twin_parent (e : (word s).row.value x = (word s).row.value (x+1)) :
    (word s).row.forest.parent x = (word s).row.forest.parent (x+1) := by
  suffices l : ∀ p, (word s).row.forest.parent x = some p ↔
      (word s).row.forest.parent (x+1) = some p by
    cases a : (word s).row.forest.parent x with
    | some p => exact ((l p).mp a).symm
    | none =>
      cases b : (word s).row.forest.parent (x+1) with
      | some p => rw [(l p).mpr b] at a; contradiction
      | none => rfl
  intro q
  let v := (word s).row.value
  change restrictedParent linearForest v x = some q ↔ restrictedParent linearForest v (x+1) = some q
  have b (j : ℕ) (l : ZeroY.Forest.Ancestor linearForest.parent (x+1) j)
      (u : v j < v (x+1)) : ZeroY.Forest.Ancestor linearForest.parent x j := by
    have r := ZeroY.Forest.ancestor_lt linearForest.parent_left l
    have t : j ≠ x := by rintro rfl; exact u.ne e
    exact ZeroY.linearParent_ancestor_of_lt (by omega)
  have f (j : ℕ) (l : ZeroY.Forest.Ancestor linearForest.parent x j) :
      ZeroY.Forest.Ancestor linearForest.parent (x+1) j :=
    ZeroY.linearParent_ancestor_of_lt ((ZeroY.Forest.ancestor_lt linearForest.parent_left l).trans
      (Nat.lt_succ_self _))
  change v x = v (x+1) at e
  rw [restrictedParent_some_iff,restrictedParent_some_iff,e]
  exact ⟨fun ⟨d,l,u,m⟩ => ⟨f q d,l,u,fun i j k t => m i (b _ j t) k t⟩,
    fun ⟨d,l,u,m⟩ => ⟨b q d u,l,u,fun i j => m i (f i j)⟩⟩

theorem sibling (A : Row) (e : A.value x = A.value y)
    (a : A.forest.parent x = A.forest.parent y) :
    A.next.value x = A.next.value y ∧ A.next.forest.parent x = A.next.forest.parent y := by
  have t : A.difference x = A.difference y := by rw [Row.difference,Row.difference,a,e]
  refine ⟨t,?_⟩
  have k (p : ℕ) : restrictedParent A.forest A.difference x = some p ↔
      restrictedParent A.forest A.difference y = some p := by
    simp only [restrictedParent_some_iff,t,ZeroY.Forest.ancestor_iff_of_parent_eq a]
  change restrictedParent _ _ _ = restrictedParent _ _ _
  cases d : restrictedParent A.forest A.difference x with
  | some p => exact ((k p).mp d).symm
  | none =>
    cases r : restrictedParent A.forest A.difference y with
    | some p => rw [(k p).mpr r] at d; contradiction
    | none => rfl

theorem twins (e : (word s).row.value x = (word s).row.value (x+1)) (r : ℕ) :
    (band s 0 r).value x = (band s 0 r).value (x+1) ∧
    (band s 0 r).forest.parent x = (band s 0 r).forest.parent (x+1) := by
  induction r with
  | zero => exact ⟨e,twin_parent e⟩
  | succ r ih => exact sibling _ ih.1 ih.2

theorem twin_chip (e : (word s).row.value x = (word s).row.value (x+1))
    (u : Chip s x h z p a) : Chip s (x+1) h z p a := by
  refine ⟨?_,(twins e h).1.symm.trans u.tip,(twins e 0).2.symm.trans u.bottom,
    fun r l v => (twins e r).2.symm.trans (u.inner r l v)⟩
  rw [← u.ht]
  apply Nat.le_antisymm
  · apply (live_iff_le_height _ ((word s).positive x) _).mp
    change 0 < (band s 0 (height (word s).row (x+1))).value x
    rw [(twins e _).1]
    exact height_live _ ((word s).positive _)
  apply (live_iff_le_height _ ((word s).positive (x+1)) _).mp
  change 0 < (band s 0 (height (word s).row x)).value (x+1)
  rw [← (twins e _).1]
  exact height_live _ ((word s).positive _)

#print axioms twin_chip

end Seed

end OneY.WeakTR
