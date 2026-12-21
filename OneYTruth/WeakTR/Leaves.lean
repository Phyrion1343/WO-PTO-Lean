import OneYTruth.WeakTR.Packets

/-! A top-two leaf one level above its sponsor makes a genuine extracted payment. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s : ZeroY.Expr} {x h z p a m b : ℕ}

theorem Chip.top (u : Chip s x h z p a) : topValue (word s).row x = z := by
  rw [topValue,u.ht]
  exact u.tip

theorem leaf (u : Chip s x (h+1) 2 p a) (d : 0 < h)
    (e : height (word s).row a = h) (v : topValue (word s).row a = 1) :
    BadAt (word s) 1 0 x a := by
  let M := mountain (word s).row (word s).positive
  have j : M.height x = h+1 := u.ht
  have r : M.topForest.parent x = some a := by
    rw [M.topForest_parent_some_iff,j,Nat.add_sub_cancel]
    exact ⟨Nat.succ_pos _,(M.rootAt_eq_iff_path e).mpr (.inl
      (.direct (u.inner h d (Nat.lt_succ_self _))))⟩
  refine ⟨?_,u.top.trans (congrArg (·+1) v).symm⟩
  change (rawExtract (word s).row (word s).positive).forest.parent x = _
  rw [rawExtract_parent_eq_topForest]
  apply (restrictedParent_some_iff M.topForest (topValue (word s).row) x a).mpr
  rw [u.top,v]
  refine ⟨Relation.TransGen.single r,by decide,by decide,?_⟩
  intro q w _ _
  rcases ZeroY.Forest.ancestor_eq_or_below_parent r w with k|k
  · omega
  exact (ZeroY.Forest.ancestor_lt M.topForest.parent_left k).le

theorem leaves (v : b ≤ m) :
    BadAt (word (F m)) 1 0 (f b) 7 ∧ BadAt (word (F m)) 1 0 (g b) 7 := by
  obtain ⟨e,u,w,_⟩ := packets v
  exact ⟨leaf u (by decide) e.ht e.top,leaf w (by decide) e.ht e.top⟩

abbrev crop (s : ZeroY.Expr) (i : ℕ) := s.take (i+1)

theorem bad_crop {k r : ℕ} (a : x < s.values.length) (h : BadAt (word s) k r x p) :
    Hit (crop s x) k r p := by
  have l : (crop s x).values.length-1 = x := by
    change (s.values.take (x+1)).length-1 = _
    rw [List.length_take,min_eq_left a,Nat.add_sub_cancel]
  have b := (sequence_take_layers_agree s.values s.legal (x+1) k).rows r
  have c := Nat.lt_succ_self x
  have d := ((band s k r).forest.parent_left h.1).trans c
  rw [Hit,l]
  exact ⟨(b.2 _ c).symm.trans h.1,(b.1 _ c).symm.trans
    (h.2.trans (congrArg (·+1) (b.1 _ d)))⟩

theorem crop_leaves (v : b ≤ m) :
    Hit (crop (F m) (f b)) 1 0 7 ∧ Hit (crop (F m) (g b)) 1 0 7 := by
  refine ⟨bad_crop ?_ (leaves v).1,bad_crop ?_ (leaves v).2⟩
  · rw [theta_width,f_eq]; omega
  rw [theta_width,g_eq]; omega

#print axioms crop_leaves

end Seed

end OneY.WeakTR
