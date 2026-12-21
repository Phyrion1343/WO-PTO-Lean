import OneYTruth.WeakTR.TailReplay

/-! The suffix simulation in an arbitrary model of the temporary number theory. -/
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

theorem match_step (m : ℕ) (i j a b q : N) (u : MatchTail A m i j a b)
    (d : B.test (stepIndex m) j q) (t : InnerStep h A m j q (plus h A a b)) :
    ∃ p, B.test (stepIndex m) i p ∧ MatchTail A m p q a b := by
  let w := variableAt B 0
  let x := variableAt B 1
  let y := variableAt B 2
  let z := variableAt B 3
  let v := variableAt B 4
  let k := variableAt B 5
  let o := y.call z (plusNo h) A
  let l := x.use (widthNo h m)
  let C := (o.lt l).and ((((v.use (widthNo h m)).succ A).eq l).or (x.rel o (withinIndex m)))
  let D := (w.tailTest x y z A m).imp ((x.rel v (stepIndex m)).imp (C.imp
    (((w.rel k (stepIndex m)).and (k.tailTest v y z A m)).ex 5)))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then a else
    if n = 3 then b else q
  refine D.send h ?_ τ u d t
  intro σ r e g
  rw [step_std] at e
  change Child m (σ 1) (σ 4) at e
  change σ 2 + σ 3 < width m (σ 1) ∧ (width m (σ 4)+1 = width m (σ 1) ∨
    standard (withinIndex m) (σ 1) (σ 2 + σ 3)) at g
  rw [within_std] at g
  change ∃ p, standard (stepIndex m) (σ 0) p ∧ twins m p (σ 4) (σ 2) (σ 3)
  rw [step_std]
  exact mirror r e g.1 g.2

#print axioms match_step

end Internal
end Script

end OneY.WeakTR
