import OneYTruth.WeakTR.FrameEnds

/-! Elementary order properties of the back projection and of the strict-prefix deletion, transferred to all internal numbers. -/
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

theorem back_order (d u x y : N) :
    project h A d u (A.raw.S u) = A.raw.S d ∧
    (¬B.test lessIndex x (A.raw.S u) → B.test lessIndex x y →
      B.test lessIndex (project h A d u x) (project h A d u y)) := by
  let p := variableAt B 0
  let q := variableAt B 1
  let i := variableAt B 2
  let j := variableAt B 3
  let D := ((TermAt.project h p q (q.succ A) A).eq (p.succ A)).and
    ((i.lt (q.succ A)).not.imp ((i.lt j).imp
      ((TermAt.project h p q i A).lt (TermAt.project h p q j A))))
  let τ (n : ℕ) := if n = 0 then d else if n = 1 then u else if n = 2 then x else y
  refine D.send h ?_ τ
  intro σ
  change back (σ 0) (σ 1) (σ 1+1) = σ 0+1 ∧ (¬σ 2 < σ 1+1 → σ 2 < σ 3 →
    back (σ 0) (σ 1) (σ 2) < back (σ 0) (σ 1) (σ 3))
  unfold back
  omega

include h in
theorem lift_lt (x y : N) :
    B.test lessIndex (A.raw.S x) (A.raw.S y) ↔ B.test lessIndex x y := by
  let p := variableAt B 0
  let q := variableAt B 1
  let d := (p.succ A).lt (q.succ A)
  let τ (n : ℕ) := if n = 0 then x else y
  exact ⟨(d.imp (p.lt q)).send h (fun _ => Nat.lt_of_succ_lt_succ) τ,
    ((p.lt q).imp d).send h (fun _ => Nat.succ_lt_succ) τ⟩

theorem visible_bound (m : ℕ) (i r y x : N) (v : B.test lessIndex y ((widthNo h m).app i))
    (e : Parent A m i r y x) : B.test lessIndex x y ∧ B.test lessIndex r y := by
  let p := variableAt B 0
  let q := variableAt B 1
  let a := variableAt B 2
  let b := variableAt B 3
  let D := (a.lt (p.use (widthNo h m))).imp
    ((p.parent q a b A m).imp ((b.lt a).and (q.lt a)))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then r else if n = 2 then y else x
  refine D.send h ?_ τ v e
  intro σ l k
  change σ 2 < width m (σ 0) at l
  change atPar m (σ 0) (σ 1) (σ 2) = some (σ 3) at k
  rw [atPar_eq l] at k
  exact bounded_parent k

theorem prefix_parent (m : ℕ) (i j r y x : N) (step : B.test (stepIndex m) i j)
    (v : B.test lessIndex y ((widthNo h m).app j))
    (w : (widthNo h m).app i = A.raw.S ((widthNo h m).app j))
    (e : Parent A m j r y x) : Parent A m i r y x := by
  let p := variableAt B 0
  let q := variableAt B 1
  let a := variableAt B 2
  let b := variableAt B 3
  let t := variableAt B 4
  let u := q.use (widthNo h m)
  let D := (p.rel q (stepIndex m)).imp ((b.lt u).imp
    (((p.use (widthNo h m)).eq (u.succ A)).imp
      ((q.parent a b t A m).imp (p.parent a b t A m))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then r else
    if n = 3 then y else x
  refine D.send h ?_ τ step v w e
  intro σ d l f k
  change standard (stepIndex m) (σ 0) (σ 1) at d
  rw [step_std] at d
  change σ 3 < width m (σ 1) at l
  change width m (σ 0) = width m (σ 1)+1 at f
  change atPar m (σ 1) (σ 2) (σ 3) = some (σ 4) at k
  rw [atPar_eq l,(expr_step d).2] at k
  have t : σ 3 < last (expr m (σ 0)) := by unfold last; rw [← width,f]; omega
  exact (atPar_eq (show σ 3 < width m (σ 0) by omega) _).trans
    ((((frozen _ (digit m (σ 1))).rows _).2 _ t).trans k)

#print axioms prefix_parent
#print axioms back_order

end Internal
end Script

end OneY.WeakTR
