import OneYTruth.WeakTR.SplitBand

/-! Within a new child interval no column can name any column from another split interval as its parent. -/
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

theorem split_no_cross (m : ℕ) (i z a x c b r y t : N) (step : B.test (stepIndex m) i z)
    (p : Sibling A m i a x c) (pay : Pays A m i A.raw.zero A.raw.zero c)
    (l : ¬ B.test lessIndex ((countNo h m).app z) b)
    (k : ¬ B.test lessIndex t ((gateNo h m).eval A i b))
    (v : B.test lessIndex t ((stopNo h m).eval A i b))
    (q : ¬ B.test lessIndex y ((stopNo h m).eval A i b))
    (w : B.test lessIndex y ((widthNo h m).app z)) :
    ¬Parent A m z r y t := by
  let j₀ := variableAt B 0
  let k₀ := variableAt B 1
  let d := variableAt B 2
  let t₀ := variableAt B 3
  let v₀ := variableAt B 4
  let u := variableAt B 5
  let r₀ := variableAt B 6
  let y₀ := variableAt B 7
  let p₀ := variableAt B 8
  let lo := j₀.call u (gateNo h m) A
  let hi := j₀.call u (stopNo h m) A
  let S := (p₀.lt lo).not.imp ((p₀.lt hi).imp ((y₀.lt hi).not.imp
    ((y₀.lt (k₀.use (widthNo h m))).imp (k₀.parent r₀ y₀ p₀ A m).not)))
  let D := (j₀.rel k₀ (stepIndex m)).imp ((j₀.sibling d t₀ v₀ A m).imp
    ((j₀.pays (nullAt A) (nullAt A) v₀ A m).imp (((k₀.use (countNo h m)).lt u).not.imp S)))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then z else if n = 2 then a else
    if n = 3 then x else if n = 4 then c else if n = 5 then b else if n = 6 then r else
    if n = 7 then y else t
  refine D.send h ?_ τ step p pay l k v q w
  intro σ st g e lt a₁ a₂ a₃ a₄ a₅
  rw [step_std] at st
  change Child m (σ 0) (σ 1) at st
  change ¬ digit m (σ 1) < σ 5 at lt
  change atRoot m (σ 0) = some (0,0,σ 4) at e
  change siblings m (σ 0) (σ 2) (σ 3) (σ 4) at g
  change ¬σ 8 < gate m (σ 0) (σ 5) at a₁
  change σ 8 < stop m (σ 0) (σ 5) at a₂
  change ¬σ 7 < stop m (σ 0) (σ 5) at a₃
  change σ 7 < width m (σ 1) at a₄
  change atPar m (σ 1) (σ 6) (σ 7) = some (σ 8) at a₅
  obtain ⟨v,t,q⟩ := siblings_iff.mp g
  have w := (atRoot_iff (by omega : 0 < width m (σ 0))).mp e
  rw [gate_eq w] at a₁
  rw [stop_eq w] at a₂ a₃
  rw [atPar_eq a₄,(expr_step st).2] at a₅
  rw [width,(expr_step st).2] at a₄
  exact (q.end_new w t (le_of_not_gt lt)).sealed (le_of_not_gt a₁) a₂ (le_of_not_gt a₃)
    a₄ (.direct a₅)

#print axioms split_no_cross

end Internal
end Script

end OneY.WeakTR
