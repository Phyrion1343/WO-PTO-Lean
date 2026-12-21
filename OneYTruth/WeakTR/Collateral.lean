import OneYTruth.WeakTR.Cone

/-! Transport of leaves of an arbitrary other issuer and separation of successive price bands. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

namespace Hot
variable (h : Hot s a H p)
include h

theorem room (w : full s x y) (z : ht s x+i ≤ ht s y) (v : y < last s) (l : b ≤ N) :
    ht (expand s N) (h.atCol b x)+i ≤ ht (expand s N) (h.atCol b y) := by
  rw [h.height l (w.lt.trans v),h.height l v]
  by_cases d : h.ctx.InCone x
  · rw [if_pos d,if_pos (h.cone_down w d)]
    omega
  rw [if_neg d]
  split <;> omega

theorem deeper (l : b ≤ N) (v : x < last s) : ht s x ≤ ht (expand s N) (h.atCol b x) := by
  rw [h.height l v]; split <;> omega

theorem align (w : full s y x) (d : ht s x = ht s y+1) (v : x ≠ a) :
    h.ctx.InCone x ↔ h.ctx.InCone y := by
  refine ⟨fun k => ?_,h.cone_down w⟩
  have t := (h.cone_iff.mp k).resolve_left v
  have lt := (full_lt t).trans_eq d
  exact (h.same_cone w (h.base.symm.trans_le (Nat.le_of_lt_succ lt))).mpr k

theorem raw (r : ℕ) (v : x < last s) (l : b ≤ N) :
    par (expand s N) r (h.atCol b x) = h.ctx.parent r (h.atCol b x) :=
  expandValues_parent_of_badRoot s.values s.legal N h.hit.search 0 r (h.in_range l v)

theorem bottom (d : x ≠ a) (v : x < last s) (l : b ≤ N) :
    par (expand s N) 0 (h.atCol b x) = (par s 0 x).map (h.atCol b) := by
  by_cases e : h.ctx.InCone x
  · have k := ((h.cone_iff.mp e).resolve_left d).lt
    rw [h.parent l k v.le (fun g => (v.ne g).elim)]
    exact h.ctx.parent_encode_low k v.le (by rw [h.floor]; exact h.pos) _
  rw [h.raw _ v l]
  exact h.ctx.parent_outside_all v.le e _

theorem other (g : Chip s x (ht s y+1) 2 z y) (t : 0 < ht s y)
    (v : x < last s) (l : b ≤ N) :
    Chip (expand s N) (h.atCol b x) (ht (expand s N) (h.atCol b y)+1)
      2 (h.atCol b z) (h.atCol b y) := by
  have a₀ : x ≠ a := by
    rintro rfl
    exact (by decide : (2:ℕ) ≠ 1) (g.top.symm.trans h.head)
  have w := g.above rfl t
  have E := h.align w g.ht a₀
  have v' := w.lt.trans v
  refine Chip.of_top ?_ ((h.tip l v).trans g.top) ?_ ?_
  · rw [h.height l v,h.height l v',if_congr E rfl rfl,show ht s x = ht s y+1 from g.ht]
    split <;> omega
  · rw [h.bottom a₀ v l,show par s 0 x = some z from g.bottom]; rfl
  intro r u bound
  rw [h.height l v'] at bound
  by_cases k : h.ctx.InCone x
  · rw [if_pos (E.mp k)] at bound
    have d := ((h.cone_iff.mp k).resolve_left a₀).lt
    have c : a ≤ y := h.ctx.root_le_of_inCone (E.mp k)
    have e : H ≤ ht s y := h.floor.symm.trans_le (E.mp k).1
    rw [h.parent l d v.le (fun j => (v.ne j).elim)]
    rcases lt_or_ge r H with z'|z'
    · rw [h.ctx.parent_encode_low d v.le (h.floor.symm ▸ z' : r < h.ctx.floor) b,
        show (h.ctx.mountain.row r).parent x = some y from g.inner r u (by omega)]
      rfl
    rw [h.shift _ c]
    change _ = some (y + b*h.ctx.coordinates.length)
    by_cases z'' : r ≤ H+b
    · rw [h.ctx.parent_encode_reference d v.le k b (by rw [h.floor]; exact z')
        (by rw [h.floor,h.rise,Nat.mul_one]; exact z''),
        show (h.ctx.mountain.row h.ctx.floor).parent x = some y from
          h.floor.symm ▸ g.inner H h.pos (by omega)]
      rfl
    have t₀ : r = (r-b)+b*h.ctx.rise := by rw [h.rise,Nat.mul_one]; omega
    rw [t₀,h.ctx.parent_encode_lifted d v.le k (by rw [h.floor];omega) b,
      show (h.ctx.mountain.row (r-b)).parent x = some y from g.inner (r-b) (by omega) (by omega)]
    rfl
  rw [if_neg (mt E.mpr k)] at bound
  rw [h.raw _ v l]
  exact (h.ctx.parent_outside_all (r:=r) v.le k b).trans (by
    rw [show (h.ctx.mountain.row r).parent x = some y from g.inner r u bound]
    rfl)

#print axioms room
#print axioms other

end Hot

end Seed

end OneY.WeakTR
