import OneYTruth.WeakTR.TailTransfer

/-! Replay of every move confined to a nonempty suffix, including a pure deletion, in a shorter history. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

open Seed
variable (A : Source.Numbers B)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

theorem zero_width {s : ZeroY.Expr} (d : Ground s) (l : 0 < s.values.length) :
    (expand s 0).values.length = last s := by
  rcases d.toShape.classify (List.length_pos_iff.mp l) with
    g|⟨_,_,p,_⟩|⟨_,_,_,p⟩|⟨_,_,_,_,p⟩
  · change (expandValues _ _ _).length = _
    rw [expandValues_of_no_parent _ _ _ g,List.length_take]
    exact min_eq_left (Nat.sub_le _ _)
  · rw [p.width,Nat.zero_mul,Nat.add_zero]
  · rw [p.hit.width,Nat.zero_mul,Nat.add_zero]
  rw [p.width,Nat.zero_mul,Nat.add_zero]

theorem choose_native (m i n : ℕ) (g : (expr m i).values ≠ []) :
    ∃ q, Child m i q ∧ digit m q = n := by
  let l := path m i ++ [n]
  have r : Chart.run (some (term m).val.values) l =
      some (expand (expr m i) (n)).values := by
    unfold l Chart.run
    rw [List.foldl_append]
    change Chart.advance (Chart.run _ _) (n) = _
    rw [done,← reads]
    simp [Chart.advance,g,Chart.compute_eq]
  have e : History.tree.valid (term m).val l := (Chart.run_ok _ _).mp (by rw [r]; rfl)
  let q := History.write m ⟨l,e⟩
  have u : path m q = l := by simp [q,path,History.read_write]
  refine ⟨q,⟨_,u⟩,?_⟩
  simp [digit,u,l,List.getD_eq_getElem?_getD]


theorem mirror {a b : ℕ} (u : twins m i j a b) (d : Child m j q) (v : a+b < width m j)
    (r : width m q+1 = width m j ∨ withinCut m j (a+b)) :
    ∃ p, Child m i p ∧ twins m p q a b := by
  have y := twins_iff.mp u
  have t : a < width m i := by rw [u.2.1] at v; omega
  have g := (expr_step d).2
  rcases r with e|e
  · obtain ⟨p,c,f⟩ := choose_native m i 0 (List.length_pos_iff.mp (by
      change 0 < width m i;omega))
    refine ⟨p,c,twins_iff.mpr ?_⟩
    unfold width at e
    rw [g] at e
    rw [(expr_step c).2,f,g,erase_eq (shape m j) v e]
    have h := zero_width (shape m i) ((Nat.zero_le _).trans_lt t)
    have k := zero_width (shape m j) ((Nat.zero_le _).trans_lt v)
    have m₀ := y.size
    unfold width at t
    refine ⟨by rw [h]; unfold last;omega,by rw [h,k];unfold last;omega,?_⟩
    intro x l w
    rw [h] at w
    exact y.before l w 0
  obtain ⟨p,c,f⟩ := choose_native m i (digit m q) (List.length_pos_iff.mp
    ((Nat.zero_le _).trans_lt t))
  refine ⟨p,c,twins_iff.mpr ?_⟩
  rw [(expr_step c).2,f,g]
  exact y.next (shape m i) (shape m j)
    (y.reverse_inside (shape m i) (shape m j) (withinCut_iff.mp e)) _

#print axioms mirror

end Internal
end Script

end OneY.WeakTR
