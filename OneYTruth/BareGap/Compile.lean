import OneYTruth.BareGap.Begin

/-! Bound every order refuted by the sparse calculus by a single finite ribbon. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}

open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Aux.Joint
noncomputable def origin (r N : ℕ) (h : 3 ≤ N) : Base r N (N+4) where
  p := original (r+1) (show N+2 < N+4 by omega)
  E := original (r+1) (show N+3 < N+4 by omega)
  sep := original (r+1) (show 0 < N+4 by omega)
  first := by
    apply (pos_lt (t:=0) _ _).mpr
    · exact (show 0 < N+2 by omega)
    · exact (show 0 < N+4 by omega)
    · exact (show N+2 < N+4 by omega)
  start := by
    refine ⟨0,Nat.lt_succ_self _,show N+2 < N+4 by omega,show N+3 < N+4 by omega,?_,?_⟩
    · apply (pos_lt (t:=0) _ _).mpr
      · exact Nat.lt_succ_self (N+2)
      · exact (show N+2 < N+4 by omega)
      · exact (show N+3 < N+4 by omega)
    exact Nat.le_succ (N+2)
  room := h

theorem compile (pos : 0 < r) (S : Signature 0 r 3) (Q : Presentation)
    (d : Refute (Sparse.stepTheory S) (Aux.target Q)) :
    Q.otp < seedRank (r+1+1) := by
  obtain ⟨k,b⟩ := Meter.tableau d
  let D := max (max k 50) (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let N := cap D+4
  have hm : 0 < N+4 := Nat.succ_pos _
  letI := Ribbon.wf (Nat.succ_pos r) hm
  let B := origin r N (by unfold N; omega)
  let T : Kit D r (N+4) := ⟨B,S,depth,(le_max_right _ _).trans (le_max_left _ _),pos,Q.lt⟩
  have c := b T.rules ((le_max_left _ _).trans (le_max_left _ _)) T.supplies
  letI := Q.wo
  have a := machine Q.lt B.W.E (T.start Q rfl c)
  exact a.bound.trans_lt (Ribbon.strict (Nat.succ_pos r) hm)

#print axioms compile

end OmegaY.PTO.Gap.Comp.Plane
