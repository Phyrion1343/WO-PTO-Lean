import OneY.PairPTO.NativeBlocks
import OneYTruth.WeakTR.Chain

/-! Horizontal and vertical order of payment heads in the numerical word. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

theorem floor_le (h : anc s i x y) : i ≤ ht s x ∧ i < ht s y :=
  ancestor_bounds (level (word s) 0) h

theorem common_of_lt (u : anc s i x z) (v : anc s j y z) (d : x < y) :
    anc s (min i j) x y :=
  ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
    (band s 0 _).forest.parent_left (ParentForest.ancestor_to_zeroY (down u (min_le_left _ _)))
    (ParentForest.ancestor_to_zeroY (down v (min_le_right _ _))) d)

theorem common_at (u : anc s i x z) (v : anc s j y z) (d : x < y) (l : i ≤ j) :
    anc s i x y := by simpa only [min_eq_left l] using common_of_lt u v d

/-- Two full ancestors of a common point are ordered by height. -/
theorem heads (u : full s x z) (v : full s y z) (d : x < y) : full s x y := by
  have h := common_of_lt u v d
  have e := (floor_le h).2
  rw [min_eq_left (by omega : ht s x ≤ ht s y)] at h
  exact h

theorem full_before (u : full s x z) (v : anc s j y z) (l : ht s x < j) :
    full s x y := by
  rcases lt_trichotomy x y with d|rfl|d
  · exact common_at u v d l.le
  · exact (l.not_ge (floor_le v).1).elim
  have h := common_of_lt v u d
  rw [min_eq_right l.le] at h
  exact (lt_irrefl _ (floor_le h).2).elim

theorem between (u : anc s 0 x z) (a : x < y) (b : y < z) : anc s 0 x y := by
  let V := (word s).row.value
  have recd : ∀ j, x < j → j < z → V x < V j := by
    intro j lt hi
    exact (selected_record (a := (word s).row) (F := linearForest) (fun _ => rfl) u).2 j
      (ParentForest.ancestor_of_zeroY (ZeroY.linearParent_ancestor_of_lt hi)) lt ((word s).positive j)
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have p : ∃ t, restrictedParent linearForest V y = some t := by
      cases e : restrictedParent linearForest V y with
      | some t => exact ⟨t,rfl⟩
      | none =>
        have h := (restrictedParent_none_iff _ _ _).mp e x
          (ParentForest.ancestor_of_zeroY (ZeroY.linearParent_ancestor_of_lt a)) ((word s).positive x)
        exact ((recd _ a b).not_ge h).elim
    obtain ⟨t,g⟩ := p
    have k := restrictedParent_left _ _ g
    have e := ((restrictedParent_some_iff _ _ _ _).mp g).2.2.2 x
      (ZeroY.linearParent_ancestor_of_lt a) ((word s).positive x) (recd _ a b)
    obtain rfl|d := e.eq_or_lt
    · exact .direct g
    exact .step (ih t k d (k.trans b)) g

theorem later_misses (e : ¬anc s 0 x y) (a : x < y) (b : y ≤ z) : ¬anc s 0 x z := by
  obtain rfl|d := b.eq_or_lt
  · exact e
  exact fun h => e (between h a d)

theorem old_nonempty (d : x < last s) : s.values ≠ [] := by
  intro g
  simp [last,g] at d

theorem lt_last (d : x < last s) : s.values.length = last s+1 := by
  unfold last at *
  omega

theorem strict_path {t : ZeroY.Expr} (e : ExpansionPath s u) (v : u.values ≠ [])
    (d : ExpansionPath (expand u N) t) : StrictDescent t s := by
  have k : Step (expand u N) u := step_iff_nonempty.mpr ⟨v,_,rfl⟩
  have z : StrictDescent t u := by
    obtain rfl|h := d.eq_or_strictDescent
    · exact .single k
    exact h.trans (.single k)
  obtain rfl|h := e.eq_or_strictDescent
  · exact z
  exact z.trans h

#print axioms between
#print axioms strict_path

end Seed

end OneY.WeakTR
