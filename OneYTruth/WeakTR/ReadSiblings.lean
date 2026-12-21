import OneYTruth.WeakTR.SiblingCode

/-! Uniform first-order query for the exceptional bottom split. -/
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

variable {f k : (ℕ → ℕ) → ℕ} {g l : (ℕ → N) → N}
variable {p₀ q₀ : (ℕ → ℕ) → ℕ} {p₁ q₁ : (ℕ → N) → N}

noncomputable def siblingTest (m z w : ℕ) :=
  siblings m z.unpair.1 z.unpair.2 w.unpair.1 w.unpair.2

theorem siblingTest_pr (m : ℕ) : PrimrecRel (siblingTest m) := by
  have t := Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have u := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  exact siblings_pr m (Primrec.fst.comp t) (Primrec.snd.comp t)
    (Primrec.fst.comp u) (Primrec.snd.comp u)

noncomputable def siblingIndex (m : ℕ) :=
  (standard_names (siblingTest m) (PrimrecPred.computablePred (siblingTest_pr m)).to_re).choose

def Sibling (A : Source.Numbers B) (m : ℕ) (i a x c : N) :=
  B.test (siblingIndex m) (A.raw.pair i a) (A.raw.pair x c)

noncomputable def TermAt.sibling (j : TermAt B f g) (a : TermAt B k l)
    (x : TermAt B p₀ p₁) (c : TermAt B q₀ q₁)
    (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => siblings m (f σ) (k σ) (p₀ σ) (q₀ σ))
      (fun σ => Sibling A m (g σ) (l σ) (p₁ σ) (q₁ σ)) := by
  have e : standard (siblingIndex m) = siblingTest m :=
    (standard_names _ (PrimrecPred.computablePred (siblingTest_pr m)).to_re).choose_spec
  simpa only [e,siblingTest,Sibling,Nat.unpair_pair] using
    (j.zip a A).rel (x.zip c A) (siblingIndex m)

theorem sibling_lt (m : ℕ) (i a x c : N) (p : Sibling A m i a x c) :
    B.test lessIndex a x ∧ B.test lessIndex x c ∧ B.test lessIndex c ((widthNo h m).app i) := by
  let j := variableAt B 0
  let r := variableAt B 1
  let t := variableAt B 2
  let z := variableAt B 3
  let D := (j.sibling r t z A m).imp ((r.lt t).and ((t.lt z).and (z.lt (j.use (widthNo h m)))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then a else if n = 2 then x else c
  refine D.send h ?_ τ p
  intro σ l
  obtain ⟨u,t,z⟩ := siblings_iff.mp l
  exact ⟨t.1.spine.lt,z.right,u⟩

#print axioms sibling_lt

end Internal
end Script

end OneY.WeakTR
