import OneYTruth.WeakTR.Stock

/-! The two kinds of first seam used in the finite installation. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {k : ℕ}

theorem cut_left (h : Hit s 0 k a) : a < last s :=
  (band s 0 k).forest.parent_left h.1

theorem sew (h : Hit s 0 k a) : column h 1 a = last s := by
  have t := cut_left h
  rw [column,(cut h).parentCopy_bad 1 (le_refl a)]
  change a+1*(last s-a) = _
  omega

theorem over (h : Hit s 0 k a) (v : k ≤ r) :
    par (expand s 1) r (last s) = par s r a := by
  have e := cut_left h
  have t : last s < (expand s 1).values.length := by
    rw [h.width]; unfold last at *; omega
  refine (expandValues_parent_of_badRoot s.values s.legal 1 h.search 0 r t).trans ?_
  have q := badAtTerminal_seam_parent_above _ h v 0
  rw [Nat.zero_mul,Nat.add_zero] at q
  exact q

theorem under (h : Hit s 0 k a) (v : r < k) :
    par (expand s 1) r (last s) = par s r (last s) := by
  have e := cut_left h
  have t : last s < (expand s 1).values.length := by
    rw [h.width]; unfold last at *; omega
  refine (expandValues_parent_of_badRoot s.values s.legal 1 h.search 0 r t).trans ?_
  have q := badAtTerminal_seam_parent_below _ h v 0
  rw [Nat.zero_mul,Nat.add_zero] at q
  have f : (cut h).parentCopy 0 = id := funext (cut h).parentCopy_zero
  exact q.trans (by rw [show (badAtTerminalContext (word s) h).coordinates.parentCopy 0 = id from f,Option.map_id]; rfl)

theorem shape (h : Hit s 0 k a) (d : k ≤ H) (c : Chip s a H z p y) :
    ht (expand s 1) (last s) = H ∧ (band (expand s 1) 0 H).value (last s) = z := by
  rw [← sew h]
  exact ⟨(column_height h le_rfl (cut_left h)).trans c.ht,
    (column_rows h le_rfl (cut_left h) 0 H (fun _ => d)).1.trans c.tip⟩

theorem first_seam (h : Hit s 0 1 a) (d : 1 ≤ H) (c : Chip s a H z p y)
    (e : par s 0 (last s) = some x) :
    Chip (expand s 1) (last s) H z x y :=
  ⟨(shape h d c).1,(shape h d c).2,(under h (by decide)).trans e,
    fun r t u => (over h t).trans (c.inner r t u)⟩

theorem bottom_seam (h : Hit s 0 0 a) (c : Chip s a H z p y) :
    Chip (expand s 1) (last s) H z p y :=
  ⟨(shape h (Nat.zero_le _) c).1,(shape h (Nat.zero_le _) c).2,
    (over h le_rfl).trans c.bottom,fun r t u => (over h (Nat.zero_le _)).trans (c.inner r t u)⟩

theorem copied (h : Hit s 0 k a) (d : a < x) (l : x < last s)
    (bound : k ≤ H) (c : Chip s x H z p y) : Chip (expand s 1) (column h 1 x) H z
      (column h 1 p) (column h 1 y) := by
  have u (r : ℕ) : par (expand s 1) r (column h 1 x) = (par s r x).map (column h 1) := by
    let C := badAtTerminalContext (word s) h
    have w : column h 1 x < (expand s 1).values.length := by
      rw [h.width]; exact column_lt h le_rfl l
    refine (expandValues_parent_of_badRoot s.values s.legal 1 h.search 0 r w).trans ?_
    change C.parent r (C.coordinates.parentCopy 1 x) = _
    rw [C.coordinates.parentCopy_bad 1 d.le]
    exact (C.parent_encode d l.le 1 r).trans (if_neg (fun a => l.ne a.1))
  refine ⟨(column_height h le_rfl l).trans c.ht,?_,
    (u 0).trans (by rw [show par s 0 x = some p from c.bottom]; rfl),fun r v t => ?_⟩
  · exact (column_rows h le_rfl l 0 H (fun _ => bound)).1.trans c.tip
  exact (u r).trans (by rw [show par s r x = some y from c.inner _ v t]; rfl)

#print axioms first_seam
#print axioms copied

end Seed

end OneY.WeakTR
