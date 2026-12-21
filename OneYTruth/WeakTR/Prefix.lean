import OneY.PairPTO.Endpoint
import OneYTruth.WeakTR.Heated

/-! Prefix and ancestry facts for initialising and carrying the public entries. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

abbrev Fixes (s u : ZeroY.Expr) := (word s).row.AgreesBelow (word u).row
theorem frozen (s : ZeroY.Expr) (N : ℕ) :
    Fixes s (expand s N) (last s) :=
  word_agrees fun _ l => (expandValues_prefix s.values s.legal N l).symm

theorem cropped (s : ZeroY.Expr) (x : ℕ) : Fixes s (crop s x) (x+1) :=
  word_agrees fun _ l => (List.getElem?_take_of_lt l).symm

theorem combine {v : ZeroY.Expr} (d : Fixes s u n) (l : Fixes u v m) (a : i ≤ n) (w : i ≤ m) :
    Fixes s v i :=
  ⟨fun _ p => (d.1 _ (p.trans_le a)).trans (l.1 _ (p.trans_le w)),
   fun _ p => (d.2 _ (p.trans_le a)).trans (l.2 _ (p.trans_le w))⟩

theorem keep_anc (e : Fixes s u n) (l : y < n) :
    anc s i x y ↔ anc u i x y :=
  ParentForest.ancestor_prefix_iff _ _ n (e.rows i).2 l

theorem keep_full (e : Fixes s u n) (l : y < n) (d : full s x y) :
    full u x y := by
  unfold full
  rw [← (show ht s x = ht u x from e.height (d.lt.trans l))]
  exact (keep_anc e l).mp d

theorem down (d : anc s j x y) (h : i ≤ j) : anc s i x y :=
  ParentForest.Refines.ancestor ((level (word s) 0).refines_le h) d

theorem full_lt (d : full s x y) : ht s x < ht s y :=
  (ancestor_bounds (level (word s) 0) d).2

theorem extend (d : full s x y) (l : full s y z) : full s x z :=
  d.trans (down l (full_lt d).le)

theorem no_through (l : par s 0 z = some x) (u : x < y) : ¬anc s 0 y z := by
  intro k
  rcases ZeroY.Forest.ancestor_eq_or_below_parent l (ParentForest.ancestor_to_zeroY k) with a|a
  · omega
  exact (ZeroY.Forest.ancestor_lt (band s 0 0).forest.parent_left a).not_ge u.le

theorem avoid (a : anc s i y z) (l : x < y) (d : ¬anc s i x y) : ¬anc s i x z := by
  intro w
  exact d (ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
    (band s 0 i).forest.parent_left (ParentForest.ancestor_to_zeroY w)
    (ParentForest.ancestor_to_zeroY a) l))

theorem endpoint_at (len : s.values.length = x+1)
    (d : anc s j a x) :
    ∃ u, ExpansionPath s u ∧ last u = x ∧ Fixes s u x ∧ Hit u 0 j a ∧
      ∀ r, r < j → par u r x = par s r x := by
  obtain ⟨u,path,l,pre,_,pay,_⟩ := endpoint s (k:=0) (j:=j) len (.inr rfl) d.lt
    ((score_iff (level (word s) 0) d.lt.ne).mpr d)
  have e : last u = x := by rw [last,l,Nat.add_sub_cancel]
  exact ⟨u,path,e,word_agrees pre,by rw [Hit,l,Nat.add_sub_cancel]; exact pay.bad,
    fun _ t => (pay.below _ t).symm⟩

#print axioms endpoint_at

end Seed

end OneY.WeakTR
