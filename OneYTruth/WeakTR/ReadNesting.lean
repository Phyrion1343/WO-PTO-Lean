import OneYTruth.WeakTR.ReadStrict

/-! Between two levels of the same column the earlier price is itself an edge into the later price. This is the property needed when a prefix is frozen. -/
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
set_option maxHeartbeats 1000000

theorem nesting (m : ℕ) (i x y z a b r k : N) (v : B.test lessIndex z ((widthNo h m).app i))
    (p : Toll A m i r a x z) (q : Toll A m i k b y z) (l : B.test lessIndex r k) :
    B.test lessIndex a b ∧ Toll A m i r a a b := by
  let j := variableAt B 0
  let u := variableAt B 1
  let t := variableAt B 2
  let w := variableAt B 3
  let f := variableAt B 4
  let g := variableAt B 5
  let d := variableAt B 6
  let e := variableAt B 7
  let D := (w.lt (j.use (widthNo h m))).imp ((j.toll d f u w A m).imp
    ((j.toll e g t w A m).imp ((d.lt e).imp ((f.lt g).and (j.toll d f f g A m)))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else if n = 2 then y else
    if n = 3 then z else if n = 4 then a else if n = 5 then b else if n = 6 then r else k
  refine D.send h ?_ τ v p q l
  intro σ w p q l
  change σ 3 < width m (σ 0) at w
  change priced m (σ 0) (σ 6) (σ 4) (σ 1) (σ 3) at p
  change priced m (σ 0) (σ 7) (σ 5) (σ 2) (σ 3) at q
  change σ 6 < σ 7 at l
  have v := (priced_iff w).mp p
  have t := (priced_iff w).mp q
  obtain ⟨d,g⟩ := v.price t l
  have h₁ := t.valid.1.trans_lt (t.valid.2.1.trans w)
  exact ⟨d,(priced_iff h₁).mpr ⟨⟨v.1.1,.inl rfl⟩,v.1.1 ▸ g⟩⟩

#print axioms nesting

end Internal
end Script

end OneY.WeakTR
