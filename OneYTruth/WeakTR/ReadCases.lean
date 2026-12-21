import OneYTruth.WeakTR.ReadLift

/-! Classification in a possibly nonstandard model, with the no-parent case read as an actual shortening. -/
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

theorem cases_of_child (m : ℕ) (i z : N) (e : B.test (stepIndex m) i z) :
    ∃ x, (widthNo h m).app i = A.raw.S x ∧
      ((widthNo h m).app z = x ∨ (∃ r c, Pays A m i A.raw.zero r c) ∨
        ∃ c, Pays A m i (atNum A 1) A.raw.zero c) := by
  let j := variableAt B 0
  let t := variableAt B 1
  let u := variableAt B 2
  let p := variableAt B 3
  let q := variableAt B 4
  let C := (((j.pays (nullAt A) p q A m).ex 4).ex 3).or
    ((j.pays (constAt A 1) (nullAt A) q A m).ex 4)
  let D := (j.rel t (stepIndex m)).imp ((((j.use (widthNo h m)).eq (u.succ A)).and
    (((t.use (widthNo h m)).eq u).or C)).ex 2)
  let τ (n : ℕ) := if n = 0 then i else z
  refine D.send h ?_ τ e
  intro σ k
  change standard (stepIndex m) (σ 0) (σ 1) at k
  rw [step_std] at k
  obtain ⟨l,w⟩ := expr_step k
  have a : 0 < width m (σ 0) := List.length_pos_iff.mpr l
  refine ⟨last (expr m (σ 0)),by change width m (σ 0) = last (expr m (σ 0)) + 1; unfold last; rw [← width]; omega,?_⟩
  change width m (σ 1) = last (expr m (σ 0)) ∨
    (∃ r c, atRoot m (σ 0) = some (0,r,c)) ∨ ∃ c, atRoot m (σ 0) = some (1,0,c)
  rcases (shape m _).toShape.classify l with g|⟨r,c,f,_⟩|⟨c,H,p,f⟩|⟨c,_,_,_,f⟩
  · left
    rw [width,w]
    change (expandValues _ _ _).length = _
    rw [expandValues_of_no_parent _ _ _ g,List.length_take]
    exact min_eq_left (Nat.sub_le _ _)
  · exact .inr (.inl ⟨r,c,(atRoot_iff a).mpr f⟩)
  · exact .inr (.inr ⟨c,(atRoot_iff a).mpr f.hit⟩)
  exact .inr (.inr ⟨c,(atRoot_iff a).mpr f⟩)

#print axioms cases_of_child

end Internal
end Script

end OneY.WeakTR
