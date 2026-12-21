import OneYTruth.WeakTR.ReadRoots

/-! Transfer of the owner and all the positive legs of an extracted payment. -/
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

theorem raised (m : ℕ) (i x c : N) (v : (widthNo h m).app i = A.raw.S x)
    (e : Pays A m i (atNum A 1) A.raw.zero c) :
    B.test lessIndex c x ∧ (topNo h m).eval A i c = atNum A 1 ∧
    (topNo h m).eval A i x = atNum A 2 ∧
    (heightNo h m).eval A i x = A.raw.S ((heightNo h m).eval A i c) ∧
    ∀ r, B.test lessIndex A.raw.zero r → B.test lessIndex r ((heightNo h m).eval A i x) →
      Parent A m i r x c := by
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let a := j.call u (heightNo h m) A
  let b := j.call p (heightNo h m) A
  let E := (((nullAt A).lt q).imp ((q.lt a).imp (j.parent q u p A m))).all 3
  let K := ((j.call p (topNo h m) A).eq (constAt A 1)).and
    (((j.call u (topNo h m) A).eq (constAt A 2)).and ((a.eq (b.succ A)).and E))
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp
    ((j.pays (constAt A 1) (nullAt A) p A m).imp ((p.lt u).and K))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else c
  refine D.send h ?_ τ v e
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (1,0,σ 2) at w
  have r := (shape m _).toShape.lift ((atRoot_iff (by omega : 0 < width m (σ 0))).mp w)
  have z : σ 1 < width m (σ 0) := by omega
  have y : σ 1 = last (expr m (σ 0)) := by unfold last; rw [← width,t]; omega
  have d := r.spine.lt.trans_eq y.symm
  have g := d.trans z
  obtain ⟨w,k,l,_⟩ := r
  refine ⟨d,(atTop_eq g).trans w,(atTop_eq z).trans ?_,(atHeight_eq z).trans ?_,?_⟩
  · exact y.symm ▸ l.top
  · exact (show ht (expr m (σ 0)) (σ 1) = ht (expr m (σ 0)) (σ 2)+1 from
      y.symm ▸ l.ht).trans (congrArg Nat.succ (atHeight_eq g).symm)
  change ∀ r, 0 < r → r < atHeight m (σ 0) (σ 1) → atPar m (σ 0) r (σ 1) = some (σ 2)
  intro r i j
  rw [atHeight_eq z,y,show ht _ _ = _ from l.ht] at j
  rw [atPar_eq z,y]
  exact l.inner r i j

theorem ground (m : ℕ) (i x c y : N) (v : (widthNo h m).app i = A.raw.S x)
    (e : Pays A m i (atNum A 1) A.raw.zero c) (z : (heightNo h m).eval A i c = A.raw.zero)
    (a : B.test lessIndex c y) (b : ¬B.test lessIndex x y) :
    (heightNo h m).eval A i y = atNum A 1 ∧ (topNo h m).eval A i y = atNum A 2 ∧
      Parent A m i A.raw.zero y c := by
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let g := ((j.call q (heightNo h m) A).eq (constAt A 1)).and
    (((j.call q (topNo h m) A).eq (constAt A 2)).and (j.parent (nullAt A) q p A m))
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp
    ((j.pays (constAt A 1) (nullAt A) p A m).imp
      (((j.call p (heightNo h m) A).eq (nullAt A)).imp
        ((p.lt q).imp ((u.lt q).not.imp g))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else if n = 2 then c else y
  refine D.send h ?_ τ v e z a b
  intro σ t w h l d
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (1,0,σ 2) at w
  change σ 2 < σ 3 at l
  change ¬σ 1 < σ 3 at d
  have r := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  have v : σ 3 < width m (σ 0) := by omega
  have z : ht (expr m (σ 0)) (σ 2) = 0 := (atHeight_eq (l.trans v)).symm.trans h
  have k := ground_interval m (genuine m _) r z _ l (by unfold last; rw [← width,t]; omega)
  exact ⟨(atHeight_eq v).trans k.ht,(atTop_eq v).trans k.tip,(atPar_eq v _).trans k.chip.bottom⟩

#print axioms raised
#print axioms ground

end Internal
end Script

end OneY.WeakTR
