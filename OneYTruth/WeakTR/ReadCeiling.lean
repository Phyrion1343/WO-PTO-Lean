import OneYTruth.WeakTR.ReadPrices

/-! The model sees the maximal sender at a raised cut and a strict price inequality everywhere else. -/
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
set_option maxHeartbeats 750000

theorem ceiling (m : ℕ) (i x c : N) (v : (widthNo h m).app i = A.raw.S x)
    (e : Pays A m i (atNum A 1) A.raw.zero c) :
    Toll A m i ((heightNo h m).eval A i c) c c x ∧
      ∀ r a y, Toll A m i r a y x →
        B.test lessIndex a c ∨ a = c ∧ y = c ∧ r = (heightNo h m).eval A i c := by
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let r := variableAt B 3
  let a := variableAt B 4
  let y := variableAt B 5
  let t := j.call p (heightNo h m) A
  let l := (a.lt p).or ((a.eq p).and ((y.eq p).and (r.eq t)))
  let b := ((((j.toll r a y u A m).imp l).all 5).all 4).all 3
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp
    ((j.pays (constAt A 1) (nullAt A) p A m).imp ((j.toll t p p u A m).and b))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else c
  refine D.send h ?_ τ v e
  intro σ w z
  change width m (σ 0) = σ 1+1 at w
  change atRoot m (σ 0) = some (1,0,σ 2) at z
  change priced m (σ 0) (atHeight m (σ 0) (σ 2)) (σ 2) (σ 2) (σ 1) ∧
    ∀ r a y, priced m (σ 0) r a y (σ 1) →
      a < σ 2 ∨ a = σ 2 ∧ y = σ 2 ∧ r = atHeight m (σ 0) (σ 2)
  have v := (atRoot_iff (by omega : 0 < width m (σ 0))).mp z
  have k : σ 1 < width m (σ 0) := by omega
  have f : σ 1 = last (expr m (σ 0)) := by unfold last; rw [← width,w]; omega
  have l := ((shape m _).toShape.lift v).spine.lt.trans_eq f.symm
  rw [atHeight_eq (l.trans k)]
  obtain ⟨d,b⟩ := CostRoot.hot v (shape m _).toShape
  refine ⟨(priced_iff k).mpr (f.symm ▸ d),?_⟩
  intro r a y z
  exact (b r a y (f ▸ (priced_iff k).mp z)).imp_left And.left

#print axioms ceiling

end Internal
end Script

end OneY.WeakTR
