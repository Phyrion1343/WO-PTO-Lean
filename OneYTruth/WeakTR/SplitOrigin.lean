import OneYTruth.WeakTR.SplitTransfer

/-! The old children strictly before the split form an unchanged prefix. Every remaining child is a copy of the paid one. -/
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

theorem split_origin (m : ℕ) (i z a x c y : N) (step : B.test (stepIndex m) i z)
    (p : Sibling A m i a x c) (pay : Pays A m i A.raw.zero A.raw.zero c)
    (g : Sibling A m z a x y) :
    B.test lessIndex y c ∧ Sibling A m i a x y ∨
    ∃ b, ¬ B.test lessIndex ((countNo h m).app z) b ∧ (gateNo h m).eval A i b = y := by
  let j := variableAt B 0
  let k := variableAt B 1
  let r := variableAt B 2
  let t := variableAt B 3
  let v := variableAt B 4
  let w := variableAt B 5
  let b := variableAt B 6
  let u := nullAt A
  let E := (((k.use (countNo h m)).lt b).not.and ((j.call b (gateNo h m) A).eq w)).ex 6
  let D := (j.rel k (stepIndex m)).imp ((j.sibling r t v A m).imp
    ((j.pays u u v A m).imp ((k.sibling r t w A m).imp
      (((w.lt v).and (j.sibling r t w A m)).or E))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then z else if n = 2 then a else
    if n = 3 then x else if n = 4 then c else y
  refine D.send h ?_ τ step p pay g
  intro σ st g e k₁
  rw [step_std] at st
  change Child m (σ 0) (σ 1) at st
  change atRoot m (σ 0) = some (0,0,σ 4) at e
  change siblings m (σ 0) (σ 2) (σ 3) (σ 4) at g
  change siblings m (σ 1) (σ 2) (σ 3) (σ 5) at k₁
  change σ 5 < σ 4 ∧ siblings m (σ 0) (σ 2) (σ 3) (σ 5) ∨
    ∃ b, ¬digit m (σ 1) < b ∧ gate m (σ 0) b = σ 5
  obtain ⟨v,t,q⟩ := siblings_iff.mp g
  have w := (atRoot_iff (by omega : 0 < width m (σ 0))).mp e
  rw [siblings_iff,width,(expr_step st).2] at k₁
  rcases (q.substitute (shape m _).toShape w t (digit m (σ 1)) _).mp
      (child_iff.mpr ⟨k₁.1,k₁.2.2⟩) with ⟨l,p⟩|⟨b,l,p⟩
  · obtain ⟨a,d⟩ := child_iff.mp p
    exact .inl ⟨l,siblings_iff.mpr ⟨a,t,d⟩⟩
  exact .inr ⟨b,l.not_gt,(gate_eq w b).trans p⟩

#print axioms split_origin

end Internal
end Script

end OneY.WeakTR
