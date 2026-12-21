import OneYTruth.WeakTR.SplitShield

/-! The genuine immediate-history tree has all copy counts at every non-leaf, even in a nonstandard model. -/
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

theorem choose_count (m : ℕ) (i z k : N) (step : B.test (stepIndex m) i z) :
    ∃ j, B.test (stepIndex m) i j ∧ (countNo h m).app j = k := by
  let j := variableAt B 0
  let v := variableAt B 1
  let t := variableAt B 2
  let w := variableAt B 3
  let D := (j.rel v (stepIndex m)).imp
    (((j.rel w (stepIndex m)).and ((w.use (countNo h m)).eq t)).ex 3)
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then z else k
  refine D.send h ?_ τ step
  intro σ st
  rw [step_std] at st
  change Child m (σ 0) (σ 1) at st
  change ∃ j, standard (stepIndex m) (σ 0) j ∧ digit m j = σ 2
  rw [step_std]
  have g := (expr_step st).1
  let l := path m (σ 0) ++ [σ 2]
  have r : Chart.run (some (term m).val.values) l =
      some (expand (expr m (σ 0)) (σ 2)).values := by
    unfold l Chart.run
    rw [List.foldl_append]
    change Chart.advance (Chart.run _ _) (σ 2) = _
    rw [done,← reads]
    simp [Chart.advance,g,Chart.compute_eq]
  have e : History.tree.valid (term m).val l := (Chart.run_ok _ _).mp (by rw [r]; rfl)
  let q := History.write m ⟨l,e⟩
  have u : path m q = l := by simp [q,path,History.read_write]
  refine ⟨q,⟨_,u⟩,?_⟩
  simp [digit,u,l,List.getD_eq_getElem?_getD]

theorem digit_unique (m : ℕ) (i j k : N)
    (a : B.test (stepIndex m) i j) (b : B.test (stepIndex m) i k)
    (c : (countNo h m).app j = (countNo h m).app k) : j = k := by
  let u := variableAt B 0
  let v := variableAt B 1
  let w := variableAt B 2
  let D := (u.rel v (stepIndex m)).imp ((u.rel w (stepIndex m)).imp
    (((v.use (countNo h m)).eq (w.use (countNo h m))).imp (v.eq w)))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else k
  refine D.send h ?_ τ a b c
  intro σ e t p
  rw [step_std] at e t
  change Child m (σ 0) (σ 1) at e
  change Child m (σ 0) (σ 2) at t
  change digit m (σ 1) = digit m (σ 2) at p
  apply Script.inject (m:=m)
  change path m (σ 1) = path m (σ 2)
  rw [dig e,dig t,p]

#print axioms choose_count
#print axioms digit_unique

end Internal
end Script

end OneY.WeakTR
