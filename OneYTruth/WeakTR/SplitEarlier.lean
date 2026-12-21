import OneYTruth.WeakTR.SplitOrigin

/-! Bidirectional preservation before the split and a rightmost-child bound in the arithmetic model. -/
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

include h in
theorem split_prefix (m : ℕ) (i z a x c y : N) (step : B.test (stepIndex m) i z)
    (p : Sibling A m i a x c) (pay : Pays A m i A.raw.zero A.raw.zero c)
    (g : Sibling A m i a x y) :
    y = c ∨ B.test lessIndex y c ∧ Sibling A m z a x y := by
  let j := variableAt B 0
  let k := variableAt B 1
  let r := variableAt B 2
  let t := variableAt B 3
  let v := variableAt B 4
  let w := variableAt B 5
  let u := nullAt A
  let D := (j.rel k (stepIndex m)).imp ((j.sibling r t v A m).imp
    ((j.pays u u v A m).imp ((j.sibling r t w A m).imp
      ((w.eq v).or ((w.lt v).and (k.sibling r t w A m))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then z else if n = 2 then a else
    if n = 3 then x else if n = 4 then c else y
  refine D.send h ?_ τ step p pay g
  intro σ st g e k₁
  rw [step_std] at st
  change Child m (σ 0) (σ 1) at st
  change atRoot m (σ 0) = some (0,0,σ 4) at e
  change siblings m (σ 0) (σ 2) (σ 3) (σ 4) at g
  change siblings m (σ 0) (σ 2) (σ 3) (σ 5) at k₁
  change σ 5 = σ 4 ∨ σ 5 < σ 4 ∧ siblings m (σ 1) (σ 2) (σ 3) (σ 5)
  obtain ⟨v,t,q⟩ := siblings_iff.mp g
  have w := (atRoot_iff (by omega : 0 < width m (σ 0))).mp e
  obtain ⟨l,_,r⟩ := siblings_iff.mp k₁
  have a₀ := child_iff.mpr ⟨l,r⟩
  rcases (q.before_all (shape m _).toShape w t a₀).eq_or_lt with z|z
  · exact .inl z
  have p := (q.substitute (shape m _).toShape w t (digit m (σ 1)) _).mpr (.inl ⟨z,a₀⟩)
  have u := child_iff.mp p
  right
  rw [siblings_iff,width,(expr_step st).2]
  exact ⟨z,u.1,t.kept (q.right.trans (cut_left w)) (frozen _ _),u.2⟩

#print axioms split_prefix

end Internal
end Script

end OneY.WeakTR
