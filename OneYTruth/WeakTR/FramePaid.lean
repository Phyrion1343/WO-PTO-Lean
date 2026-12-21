import OneYTruth.WeakTR.FrameNames

/-! The payment remains present at every intermediate endpoint, even at a nonstandard copy number. -/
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

theorem frame_paid (m : ℕ) (i l k c n : N) (v : (widthNo h m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) :
    let u := (stopNo h m).eval A i n
    let d := (gateNo h m).eval A i n
    let z := (stopNo h m).eval A i (A.raw.S n)
    B.test lessIndex d u ∧ Leg A m i n k u d ∧ B.test lessIndex u z ∧
    project h A d u (A.raw.S z) = A.raw.S u := by
  let τ (index : ℕ) := if index = 0 then i else if index = 1 then l else if index = 2 then k else if index = 3 then c else n
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let b := variableAt B 4
  let U := j.call b (stopNo h m) A
  let V := j.call (b.succ A) (stopNo h m) A
  let C := j.call b (gateNo h m) A
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) p q A m).imp
    ((C.lt U).and ((j.leg b p U C A m).and ((U.lt V).and
      ((TermAt.project h C U (V.succ A) A).eq (U.succ A))))))
  refine D.send h ?_ τ v e
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (0,σ 2,σ 3) at w
  have a := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  change gate m (σ 0) (σ 4) < stop m (σ 0) (σ 4) ∧
    legAt m (σ 0) (σ 4) (σ 2) (stop m (σ 0) (σ 4)) = some (gate m (σ 0) (σ 4)) ∧
    stop m (σ 0) (σ 4) < stop m (σ 0) (σ 4+1) ∧
    back (gate m (σ 0) (σ 4)) (stop m (σ 0) (σ 4)) (stop m (σ 0) (σ 4+1)+1) =
      stop m (σ 0) (σ 4)+1
  rw [gate_eq a,stop_eq a,stop_eq a,legAt_eq a]
  refine ⟨Cold.finish_lt _ _,Cold.pay _ _,Cold.growing _ _,?_⟩
  unfold back
  rw [Cold.finish_next,Cold.finish,Cold.move a le_rfl,Cold.move a (cut_left a).le]
  have := cut_left a
  omega

theorem frame_bounds (m : ℕ) (i l k c n r y x : N) (v : (widthNo h m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c)
    (g : B.test lessIndex y (A.raw.S ((stopNo h m).eval A i n))) (f : Leg A m i n r y x) :
    B.test lessIndex x y ∧ B.test lessIndex r y := by
  let τ (index : ℕ) := if index = 0 then i else if index = 1 then l else if index = 2 then k else if index = 3 then c else if index = 4 then n else if index = 5 then r else if index = 6 then y else x
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let b := variableAt B 4
  let r := variableAt B 5
  let y := variableAt B 6
  let x := variableAt B 7
  let U := j.call b (stopNo h m) A
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) p q A m).imp
    ((y.lt (U.succ A)).imp ((j.leg b r y x A m).imp ((x.lt y).and (r.lt y)))))
  refine D.send h ?_ τ v e g f
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (0,σ 2,σ 3) at w
  have a := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  intro g f
  change σ 6 < stop m (σ 0) (σ 4)+1 at g
  change legAt m (σ 0) (σ 4) (σ 5) (σ 6) = some (σ 7) at f
  rw [stop_eq a] at g
  rw [legAt_eq a] at f
  exact Cold.bounds a (Nat.le_of_lt_succ g) f

#print axioms frame_paid
#print axioms frame_bounds

end Internal
end Script

end OneY.WeakTR
