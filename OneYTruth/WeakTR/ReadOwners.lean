import OneYTruth.WeakTR.ReadCases

/-! Every raised payment has a direct leaf or a two-edge bottom spine to the same owner. A secondary leaf can never be a positive target. -/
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

theorem spine (m : ℕ) (i x c : N) (v : (widthNo h m).app i = A.raw.S x)
    (e : Pays A m i (atNum A 1) A.raw.zero c) :
    Parent A m i A.raw.zero x c ∨
    ∃ p, Parent A m i A.raw.zero x p ∧ Parent A m i A.raw.zero p c ∧
      B.test lessIndex A.raw.zero ((heightNo h m).eval A i c) ∧
      (topNo h m).eval A i p = atNum A 2 ∧
      (heightNo h m).eval A i p = (heightNo h m).eval A i x ∧
      ∀ r, B.test lessIndex A.raw.zero r → B.test lessIndex r ((heightNo h m).eval A i p) →
        Parent A m i r p c := by
  let j := variableAt B 0
  let u := variableAt B 1
  let k := variableAt B 2
  let p := variableAt B 3
  let r := variableAt B 4
  let z := nullAt A
  let d := j.call p (heightNo h m) A
  let H := ((z.lt r).imp ((r.lt d).imp (j.parent r p k A m))).all 4
  let L := ((j.call p (topNo h m) A).eq (constAt A 2)).and
    ((d.eq (j.call u (heightNo h m) A)).and H)
  let M := ((j.parent z u p A m).and ((j.parent z p k A m).and
    ((z.lt (j.call k (heightNo h m) A)).and L))).ex 3
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp
    ((j.pays (constAt A 1) z k A m).imp ((j.parent z u k A m).or M))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else c
  refine D.send h ?_ τ v e
  intro σ a t
  change width m (σ 0) = σ 1+1 at a
  change atRoot m (σ 0) = some (1,0,σ 2) at t
  have b := (shape m _).toShape.lift ((atRoot_iff (by omega : 0 < width m (σ 0))).mp t)
  have l : σ 1 < width m (σ 0) := by omega
  have y : σ 1 = last (expr m (σ 0)) := by unfold last; rw [← width,a]; omega
  have c₀ := b.spine.lt.trans_eq y.symm
  obtain ⟨_,p₀,t₀,rfl|⟨h₀,g⟩⟩ := b
  · exact .inl ((atPar_eq l 0).trans (y.symm ▸ t₀.bottom))
  have pl : p₀ < width m (σ 0) := (show anc _ 0 p₀ _ from .direct t₀.bottom).lt.trans
    (y ▸ l)
  have w : atHeight m (σ 0) p₀ = ht (expr m (σ 0)) (σ 2)+1 := (atHeight_eq pl).trans g.ht
  refine .inr ⟨p₀,(atPar_eq l 0).trans (y.symm ▸ t₀.bottom),
    (atPar_eq pl 0).trans g.bottom,h₀.trans_eq (atHeight_eq (c₀.trans l)).symm,
    (atTop_eq pl).trans g.top,w.trans ((atHeight_eq l).trans (y.symm ▸ t₀.ht)).symm,?_⟩
  change ∀ r, 0 < r → r < atHeight m (σ 0) p₀ → atPar m (σ 0) r p₀ = some (σ 2)
  intro r t l
  exact (atPar_eq pl r).trans (g.inner r t (l.trans_eq w))

#print axioms spine

end Internal
end Script

end OneY.WeakTR
