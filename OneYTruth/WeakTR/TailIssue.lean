import OneYTruth.WeakTR.TailModel

/-! A positive ordinary payment gives the matching suffix immediately above its old terminal. -/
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

theorem match_start (m : ℕ) (i j p c x k₀ : N)
    (e : B.test (stepIndex m) i j) (f : B.test (stepIndex m) i p)
    (d : (countNo h m).app j = A.raw.S ((countNo h m).app p))
    (v : (widthNo h m).app i = A.raw.S x)
    (k : Pays A m i A.raw.zero k₀ c) :
    ∃ b, plus h A c b = x ∧ MatchTail A m p j c b := by
  let w := variableAt B 0
  let y := variableAt B 1
  let u := variableAt B 2
  let z := variableAt B 3
  let l := variableAt B 4
  let r := variableAt B 5
  let C := (((z.call r (plusNo h) A).eq l).and (u.tailTest y z r A m)).ex 5
  let D := (w.rel y (stepIndex m)).imp ((w.rel u (stepIndex m)).imp
    (((y.use (countNo h m)).eq ((u.use (countNo h m)).succ A)).imp
      (((w.use (widthNo h m)).eq (l.succ A)).imp
        ((w.pays (nullAt A) (variableAt B 6) z A m).imp C))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then p else
    if n = 3 then c else if n = 4 then x else k₀
  refine D.send h ?_ τ e f d v k
  intro σ g q t a b
  rw [step_std] at g q
  change Child m (σ 0) (σ 1) at g
  change Child m (σ 0) (σ 2) at q
  change digit m (σ 1) = digit m (σ 2)+1 at t
  change width m (σ 0) = σ 4+1 at a
  change atRoot m (σ 0) = some (0,σ 6,σ 3) at b
  have p := (atRoot_iff (by omega : 0 < width m (σ 0))).mp b
  have v := cut_left p
  have y : last (expr m (σ 0)) = σ 4 := by unfold last; rw [← width,a];omega
  change ∃ r, σ 3+r = σ 4 ∧ twins m (σ 2) (σ 1) (σ 3) r
  refine ⟨last (expr m (σ 0)) - σ 3,by omega,twins_iff.mpr ?_⟩
  rw [(expr_step g).2,(expr_step q).2,t]
  exact Cold.tail p _

#print axioms match_start

end Internal
end Script

end OneY.WeakTR
