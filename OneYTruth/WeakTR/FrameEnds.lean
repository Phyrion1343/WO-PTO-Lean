import OneYTruth.WeakTR.FrameRecover

/-! Identify the zero-copy frame with the original parent diagram and the strict prefix of the final frame with the actual new state. -/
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

theorem frame_zero (m : ℕ) (i l k c r y x : N) (v : (widthNo h m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) :
    (stopNo h m).eval A i A.raw.zero = l ∧
    (B.test lessIndex y (A.raw.S l) → Leg A m i A.raw.zero r y x → Parent A m i r y x) := by
  let τ (index : ℕ) := if index = 0 then i else if index = 1 then l else if index = 2 then k else if index = 3 then c else if index = 4 then i else if index = 5 then r else if index = 6 then y else x
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let r := variableAt B 5
  let y := variableAt B 6
  let x := variableAt B 7
  let U := j.call (nullAt A) (stopNo h m) A
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) p q A m).imp
    ((U.eq u).and ((y.lt (u.succ A)).imp
      ((j.leg (nullAt A) r y x A m).imp (j.parent r y x A m)))))
  refine D.send h ?_ τ v e
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (0,σ 2,σ 3) at w
  have a := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  have b : last (expr m (σ 0)) = σ 1 := by unfold last; rw [← width,t]; omega
  refine ⟨((stop_eq a 0).trans (Cold.finish_zero a)).trans b,?_⟩
  intro g f
  change σ 6 < σ 1+1 at g
  change legAt m (σ 0) 0 (σ 5) (σ 6) = some (σ 7) at f
  rw [legAt_eq a,Cold.original a _ _ (by omega)] at f
  exact (atPar_eq (show σ 6 < width m (σ 0) by omega) _).trans f

theorem frame_final (m : ℕ) (i l k c z r y x : N) (v : (widthNo h m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) (step : B.test (stepIndex m) i z) :
    (stopNo h m).eval A i ((countNo h m).app z) = (widthNo h m).app z ∧
    (B.test lessIndex y ((widthNo h m).app z) → Parent A m z r y x →
      Leg A m i ((countNo h m).app z) r y x) := by
  let τ (index : ℕ) := if index = 0 then i else if index = 1 then l else if index = 2 then k else if index = 3 then c else if index = 4 then z else if index = 5 then r else if index = 6 then y else x
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let b := variableAt B 4
  let r := variableAt B 5
  let y := variableAt B 6
  let x := variableAt B 7
  let U := j.call (b.use (countNo h m)) (stopNo h m) A
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) p q A m).imp
    ((j.rel b (stepIndex m)).imp
      ((U.eq (b.use (widthNo h m))).and (((y.lt (b.use (widthNo h m))).imp
        ((b.parent r y x A m).imp (j.leg (b.use (countNo h m)) r y x A m)))))))
  refine D.send h ?_ τ v e step
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (0,σ 2,σ 3) at w
  have a := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  intro f
  change standard (stepIndex m) (σ 0) (σ 4) at f
  rw [step_std] at f
  have g := (expr_step f).2
  have b : stop m (σ 0) (digit m (σ 4)) = width m (σ 4) := by
    rw [stop_eq a,Cold.finish_eq,width,g]
  refine ⟨b,?_⟩
  intro d p
  change σ 6 < width m (σ 4) at d
  change atPar m (σ 4) (σ 5) (σ 6) = some (σ 7) at p
  change legAt m (σ 0) (digit m (σ 4)) (σ 5) (σ 6) = some (σ 7)
  rw [atPar_eq d,g] at p
  rw [legAt_eq a,Cold.frame,if_pos (by rw [← stop_eq a,b];exact d)]
  exact p

#print axioms frame_zero
#print axioms frame_final

end Internal
end Script

end OneY.WeakTR
