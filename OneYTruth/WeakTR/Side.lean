import OneYTruth.WeakTR.Seams

/-! Converting the last unspent triple into a first-row cut, then retaining two more leaves. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

theorem crop_len (l : x < s.values.length) : (crop s x).values.length = x+1 :=
  List.length_take.trans (min_eq_left l)

theorem chip_hit (c : Chip s x 2 1 y a) : BadAt (word s) 0 1 x a := by
  have p := c.inner 1 (by decide) (by decide)
  have v : (band s 0 1).difference x = 1 := c.tip
  have t := (band s 0 1).parent_values p
  rw [Row.difference,p] at v
  change (band s 0 1).value x - (band s 0 1).value a = 1 at v
  refine ⟨p,?_⟩
  change (band s 0 1).value x = (band s 0 1).value a+1
  omega

theorem make_side (d : Stock s a H (n+1)) (w : Chip s a H 1 p y) :
    ∃ u, ExpansionPath s u ∧ last u = endAt a n+2 ∧ Fixes s u (endAt a n) ∧
      Chip u (endAt a n) H 1 (right a n) y ∧
      Chip u (endAt a n+1) (H+1) 2 (endAt a n) (endAt a n) ∧
      Chip u (endAt a n+2) (H+1) 2 (endAt a n+1) (endAt a n) := by
  let X := endAt a n
  have o : X = a + 3*n + 3 := rfl
  have l : X < s.values.length := by have := d.size; omega
  let v := crop s X
  have m : last v = X := by rw [last,crop_len l,Nat.add_sub_cancel]
  have h : Hit v 0 1 a := bad_crop l (chip_hit (d.t n (Nat.lt_succ_self n)))
  have e := cropped s X
  have k := first_seam h (by have := d.depth; omega) (w.keep e (by omega))
    (x:=right a n) (by rw [m]; exact ((d.t n (Nat.lt_succ_self n)).keep e (by omega)).bottom)
  have i : column h 1 (left a 0) = X+1 := by
    rw [column,(cut h).parentCopy_bad 1 (show a ≤ left a 0 by simp [left])]
    change left a 0 + 1 * (last v - a) = _
    unfold left; omega
  have j : column h 1 (right a 0) = X+2 := by
    rw [column,(cut h).parentCopy_bad 1 (show a ≤ right a 0 by unfold right left; omega)]
    change right a 0 + 1 * (last v - a) = _
    unfold right left; omega
  have u := copied h (x:=left a 0) (by simp [left]) (by unfold left; omega)
    (by omega) ((d.f 0 (by omega)).keep e (by unfold left; omega))
  have t := copied h (x:=right a 0) (by unfold right left; omega) (by unfold right left; omega)
    (by omega) ((d.g 0 (by omega)).keep e (by unfold right left; omega))
  rw [i,sew h,m] at u
  rw [j,i,sew h,m] at t
  rw [m] at k
  let r := expand v 1
  have valid : X+2 < r.values.length := by
    rw [h.width]
    change X+2 < last v + 1*(last v-a)
    omega
  have w' := cropped r (X+2)
  refine ⟨crop r (X+2),(path_take s _).trans ((ExpansionPath.single v 1).trans (path_take r _)),
    ?_,combine (combine e (frozen v 1) (Nat.le_succ X) m.ge) w' le_rfl (by omega),
    k.keep w' (by omega),u.keep w' (by omega),t.keep w' (by omega)⟩
  rw [last,crop_len valid,Nat.add_sub_cancel]

#print axioms make_side

end Seed

end OneY.WeakTR
