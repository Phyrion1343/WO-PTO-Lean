import OneYTruth.WeakTR.ReadSiblings

/-! Every paid row-zero split of a second chip has a full list of successors at the actual computed copy positions. -/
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

theorem split_images (m : ℕ) (i z a x c b : N) (step : B.test (stepIndex m) i z)
    (p : Sibling A m i a x c) (pay : Pays A m i A.raw.zero A.raw.zero c)
    (l : ¬ B.test lessIndex ((countNo h m).app z) b) :
    Sibling A m z a x ((gateNo h m).eval A i b) := by
  let j := variableAt B 0
  let k := variableAt B 1
  let r := variableAt B 2
  let t := variableAt B 3
  let v := variableAt B 4
  let w := variableAt B 5
  let u := nullAt A
  let D := (j.rel k (stepIndex m)).imp ((j.sibling r t v A m).imp
    ((j.pays u u v A m).imp (((k.use (countNo h m)).lt w).not.imp
      (k.sibling r t (j.call w (gateNo h m) A) A m))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then z else if n = 2 then a else
    if n = 3 then x else if n = 4 then c else b
  refine D.send h ?_ τ step p pay l
  intro σ st g e lt
  rw [step_std] at st
  change Child m (σ 0) (σ 1) at st
  change ¬ digit m (σ 1) < σ 5 at lt
  change atRoot m (σ 0) = some (0,0,σ 4) at e
  change siblings m (σ 0) (σ 2) (σ 3) (σ 4) at g
  change siblings m (σ 1) (σ 2) (σ 3) (gate m (σ 0) (σ 5))
  obtain ⟨v,t,q⟩ := siblings_iff.mp g
  have w := (atRoot_iff (by omega : 0 < width m (σ 0))).mp e
  have l := le_of_not_gt lt
  rw [siblings_iff,gate_eq w,width,(expr_step st).2]
  have d := cut_left w
  have k := frozen (expr m (σ 0)) (digit m (σ 1))
  exact ⟨Cold.fresh w l d,t.kept (q.right.trans d) k,q.images w t l⟩

#print axioms split_images

end Internal
end Script

end OneY.WeakTR
