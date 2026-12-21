import OneYTruth.WeakTR.SplitEarlier

/-! Copy offsets at a genuine split, with the same units on both sides. -/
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

theorem split_band (m : ℕ) (i c b : N)
    (pay : Pays A m i A.raw.zero A.raw.zero c)
    (pos : B.test lessIndex c ((widthNo h m).app i)) :
    (gateNo h m).eval A i A.raw.zero = c ∧
    (gateNo h m).eval A i (A.raw.S b) = (stopNo h m).eval A i b ∧
    B.test lessIndex ((gateNo h m).eval A i b) ((stopNo h m).eval A i b) := by
  let j := variableAt B 0
  let v := variableAt B 1
  let w := variableAt B 2
  let u := nullAt A
  let g := j.call w (gateNo h m) A
  let e := j.call w (stopNo h m) A
  let D := (j.pays u u v A m).imp ((v.lt (j.use (widthNo h m))).imp
    (((j.call u (gateNo h m) A).eq v).and
      (((j.call (w.succ A) (gateNo h m) A).eq e).and (g.lt e))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then c else b
  refine D.send h ?_ τ pay pos
  intro σ p k
  change atRoot m (σ 0) = some (0,0,σ 1) at p
  change σ 1 < width m (σ 0) at k
  change gate m (σ 0) 0 = σ 1 ∧ gate m (σ 0) (σ 2+1) = stop m (σ 0) (σ 2) ∧
    gate m (σ 0) (σ 2) < stop m (σ 0) (σ 2)
  have d := (atRoot_iff (by omega : 0 < width m (σ 0))).mp p
  simp only [gate_eq d,stop_eq d]
  exact ⟨Cold.col_zero _ _,Cold.next _ _,Cold.finish_lt _ _⟩

#print axioms split_band

end Internal
end Script

end OneY.WeakTR
