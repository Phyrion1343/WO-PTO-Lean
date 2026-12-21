import OneYTruth.WeakTR.ReadCeiling

/-! Every low seam in an ordinary terminal cut has a price strictly below the chosen charge. No assumption of standard row or column indices is used. -/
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
set_option maxHeartbeats 900000

theorem charge (m : ℕ) (i x c k : N) (v : (widthNo h m).app i = A.raw.S x)
    (e : Pays A m i A.raw.zero k c) :
    ∃ z, Toll A m i k z c x ∧
      ∀ r a y, B.test lessIndex r k → Toll A m i r a y x →
        B.test lessIndex a z ∧ Toll A m i r a a z := by
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let t := variableAt B 4
  let r := variableAt B 5
  let a := variableAt B 6
  let y := variableAt B 7
  let l := (r.lt q).imp ((j.toll r a y u A m).imp
    ((a.lt t).and (j.toll r a a t A m)))
  let d := ((j.toll q t p u A m).and (((l.all 7).all 6).all 5)).ex 4
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) q p A m).imp d)
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else if n = 2 then c else k
  refine D.send h ?_ τ v e
  intro σ w z
  change width m (σ 0) = σ 1+1 at w
  change atRoot m (σ 0) = some (0,σ 3,σ 2) at z
  change ∃ t, priced m (σ 0) (σ 3) t (σ 2) (σ 1) ∧
    ∀ r a y, r < σ 3 → priced m (σ 0) r a y (σ 1) →
      a < t ∧ priced m (σ 0) r a a t
  have v := (atRoot_iff (by omega : 0 < width m (σ 0))).mp z
  have k : σ 1 < width m (σ 0) := by omega
  have f : σ 1 = last (expr m (σ 0)) := by unfold last; rw [← width,w]; omega
  obtain ⟨b,d,g⟩ := CostRoot.terminal v
  have t := d.valid.1.trans_lt (d.valid.2.1.trans_eq f.symm)
  refine ⟨b,(priced_iff k).mpr (f.symm ▸ d),?_⟩
  intro r a y l z
  have q := (priced_iff k).mp z
  obtain ⟨m₁,m₂,_⟩ := g r a y l (f ▸ q)
  rw [priced_iff (t.trans k)]
  exact ⟨m₁,⟨q.1.1,.inl rfl⟩,q.1.1 ▸ m₂⟩

#print axioms charge

end Internal
end Script

end OneY.WeakTR
