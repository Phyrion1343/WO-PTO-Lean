import OneYTruth.WeakTR.Cold

/-! Ancestry and offset prices inside and outside the raised region of an upper-layer payment. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

namespace Hot
variable (h : Hot s a H p)
include h

theorem cone_iff : h.ctx.InCone x ↔ x = a ∨ full s a x := by
  constructor
  · intro d
    have m := (h.ctx.mountain.row h.ctx.floor).root_ancestor_or_eq x
    rw [show (h.ctx.mountain.row h.ctx.floor).root x = a from d.2] at m
    exact m.elim (fun k => .inr k) (fun e => .inl e.symm)
  rintro (rfl|d)
  · exact h.ctx.root_inCone
  exact ⟨(full_lt d).le,(ParentForest.root_eq_of_ancestor d).trans h.ctx.root_inCone.2⟩

theorem same_cone (d : anc s i x y) (r : H ≤ i) :
    h.ctx.InCone x ↔ h.ctx.InCone y := by
  have e := h.floor.trans_le r
  exact ⟨fun g => by_contradiction (fun t => (h.ctx.high_ancestor_outside e t d) g),
    fun t => h.ctx.high_ancestor_inCone e t d⟩

theorem cone_down (d : full s x y) : h.ctx.InCone x → h.ctx.InCone y := by
  rw [h.cone_iff,h.cone_iff]
  rintro (rfl|g)
  · exact .inr d
  exact .inr (extend g d)

theorem low (r : i ≤ H) (v : y < last s) (l : b ≤ N) :
    anc (expand s N) i (h.atCol b x) (h.atCol b y) ↔ anc s i x y := by
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) i t = (h.ctx.row i).parent t :=
    fun _ g => expandValues_parent_of_badRoot s.values s.legal N h.hit.search 0 i g
  exact (ParentForest.ancestor_prefix_iff _ _ _ eq (h.in_range l v)).trans
    (Blocks.low_path h.ctx b (r.trans_eq h.floor.symm) v.le)

theorem raised (r : H ≤ i) (v : y < last s) (l : b ≤ N) (d : h.ctx.InCone y) :
    anc (expand s N) (i+b) (h.atCol b x) (h.atCol b y) ↔ anc s i x y := by
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) (i+b) t = (h.ctx.row (i+b)).parent t :=
    fun _ g => expandValues_parent_of_badRoot s.values s.legal N h.hit.search 0 (i+b) g
  refine (ParentForest.ancestor_prefix_iff _ _ _ eq (h.in_range l v)).trans ?_
  have t := Blocks.block_lift (x:=x) h.ctx b (h.floor.trans_le r) v.le d
  rw [h.rise,Nat.mul_one] at t
  exact t

theorem outside (v : y < last s) (l : b ≤ N) (d : ¬h.ctx.InCone y) :
    anc (expand s N) i (h.atCol b x) (h.atCol b y) ↔ anc s i x y := by
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) i t = (h.ctx.row i).parent t :=
    fun _ g => expandValues_parent_of_badRoot s.values s.legal N h.hit.search 0 i g
  exact (ParentForest.ancestor_prefix_iff _ _ _ eq (h.in_range l v)).trans
    (Blocks.block_outside h.ctx b v.le d)

theorem link (k : anc s i x y) (v : y < last s) (l : b ≤ N) :
    anc (expand s N) i (h.atCol b x) (h.atCol b y) := by
  rcases le_total i H with r|r
  · exact (h.low r v l).mpr k
  by_cases d : h.ctx.InCone y
  · exact down ((h.raised r v l d).mpr k) (Nat.le_add_right _ _)
  exact (h.outside v l d).mpr k

theorem allRows (k : full s x y) (v : y < last s) (l : b ≤ N) :
    full (expand s N) (h.atCol b x) (h.atCol b y) := by
  rw [full,h.height l (k.lt.trans v)]
  split
  next d => exact (h.raised (h.floor.symm.trans_le d.1) v l (h.cone_down k d)).mpr k
  exact h.link k v l

theorem toll (w : full s z x) (k : anc s (ht s z+i) x y) (v : y < last s) (l : b ≤ N) :
    anc (expand s N) (ht (expand s N) (h.atCol b z)+i) (h.atCol b x) (h.atCol b y) := by
  rw [h.height l (w.lt.trans (k.lt.trans v))]
  split
  next d =>
    have r : H ≤ ht s z+i := (h.floor.symm.trans_le d.1).trans (Nat.le_add_right _ _)
    have t := (h.same_cone k r).mp (h.cone_down w d)
    rw [Nat.add_right_comm]
    exact (h.raised r v l t).mpr k
  exact h.link k v l

#print axioms allRows
#print axioms toll

end Hot

end Seed

end OneY.WeakTR
