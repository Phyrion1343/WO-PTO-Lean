import OneYTruth.WeakTR.Side

/-! After spending one triple, the copied g restores the hot endpoint beyond the two protected columns. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

theorem restore (len : last s = x) (d : anc s 0 y x) (w : Chip s y H z p a) :
    ∃ u, ExpansionPath s u ∧ last u = x ∧ Fixes s u x ∧ Chip u x H z p a := by
  have t : s.values.length = x+1 := by have := d.lt; unfold last at len; omega
  obtain ⟨v,e,m,b,h,_⟩ := endpoint_at t d
  let r := expand v 1
  have l : x < r.values.length := by
    rw [h.width]
    change x < last v + 1*(last v-y)
    have := d.lt; omega
  refine ⟨crop r x,e.trans ((ExpansionPath.single v 1).trans (path_take r _)),
    by rw [last,crop_len l,Nat.add_sub_cancel],
    combine (combine b (frozen v 1) le_rfl m.ge) (cropped r x) le_rfl (Nat.le_succ x),?_⟩
  have a' := bottom_seam h (w.keep b d.lt)
  rw [m] at a'
  exact a'.keep (cropped r x) (Nat.lt_succ_self x)

structure Prepared (s : ZeroY.Expr) (a H w y n : ℕ) : Prop
    extends Supply s a H (left a n) n where
  headcol : Chip s a H 1 w y
  front : Chip s (left a n) (H+1) 2 a a
  back : Chip s (right a n) (H+1) 2 (left a n) a
  D : Chip s (endAt a n) H 1 (right a n) y
  follower : Chip s (endAt a n+1) (H+1) 2 (endAt a n) (endAt a n)
  endpoint : Seed.last s = endAt a n+2

theorem restart (d : Stock s a H (n+1)) (w : Chip s a H 1 p y) :
    ∃ u, ExpansionPath s u ∧ Fixes s u (endAt a n) ∧ Prepared u a H p y n := by
  obtain ⟨v,path,l,e,k,g,t⟩ := make_side d w
  have h : anc v 0 (right a n) (endAt a n+2) := .step (.step (.direct k.bottom) g.bottom) t.bottom
  have j := d.g n (Nat.lt_succ_self n)
  obtain ⟨u,b,r,f,c⟩ := restore l h (j.keep e (by unfold right endAt; omega))
  have pre := combine e f le_rfl (by omega)
  have o : endAt a n = a+3*n+3 := rfl
  have m := w.keep pre (by omega)
  have v' : Hot u a H (left a n) := ⟨by have := d.depth; omega,
    m.ht,m.top,by rw [r]; exact c⟩
  have room : a+3*n < last u := by omega
  refine ⟨u,path.trans b,pre,⟨v',d.keep pre (by omega) (Nat.le_succ _)
    (by unfold last at room; omega),room⟩,m,
    (d.f n (by omega)).keep pre (by unfold left; omega),
    j.keep pre (by unfold right left; omega),k.keep f (by omega),g.keep f (by omega),r⟩

#print axioms restart

end Seed

end OneY.WeakTR
