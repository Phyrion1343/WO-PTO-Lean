import OneYTruth.WeakTR.CostCodes

/-! Reading the row ancestry together with its root inside a model of the temporary arithmetic diagram. -/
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
variable {f k : (ℕ → ℕ) → ℕ} {g l : (ℕ → N) → N}
variable {p₀ q₀ r₀ : (ℕ → ℕ) → ℕ} {p₁ q₁ r₁ : (ℕ → N) → N}

noncomputable def query (m z w : ℕ) :=
  priced m z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2 w.unpair.1 w.unpair.2

theorem query_pr (m : ℕ) : PrimrecRel (query m) := by
  have t := Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have u := Primrec.unpair.comp (Primrec.snd.comp t)
  exact priced_pr m (Primrec.fst.comp t) (Primrec.fst.comp u) (Primrec.snd.comp u)
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))

noncomputable def tollIndex (m : ℕ) :=
  (standard_names (query m) (PrimrecPred.computablePred (query_pr m)).to_re).choose
def Toll (A : Source.Numbers B) (m : ℕ) (i r a x y : N) :=
  B.test (tollIndex m) (A.raw.pair i (A.raw.pair r a)) (A.raw.pair x y)

noncomputable def TermAt.toll (j : TermAt B f g) (r : TermAt B k l)
    (a : TermAt B r₀ r₁) (x : TermAt B p₀ p₁) (y : TermAt B q₀ q₁)
    (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => priced m (f σ) (k σ) (r₀ σ) (p₀ σ) (q₀ σ))
      (fun σ => Toll A m (g σ) (l σ) (r₁ σ) (p₁ σ) (q₁ σ)) := by
  have c : standard (tollIndex m) = query m :=
    (standard_names _ (PrimrecPred.computablePred (query_pr m)).to_re).choose_spec
  simpa only [c,query,Toll,Nat.unpair_pair] using
    (j.zip (r.zip a A) A).rel (x.zip y A) (tollIndex m)

theorem valid (m : ℕ) (i r a x y : N) (v : B.test lessIndex y ((widthNo h m).app i))
    (g : Toll A m i r a x y) :
    ¬B.test lessIndex x a ∧ B.test lessIndex x y ∧ (heightNo h m).eval A i a = r := by
  let j := variableAt B 0
  let k := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let t := variableAt B 4
  let D := (t.lt (j.use (widthNo h m))).imp ((j.toll k p q t A m).imp
    ((q.lt p).not.and ((q.lt t).and ((j.call p (heightNo h m) A).eq k))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then r else if n = 2 then a else
    if n = 3 then x else y
  refine D.send h ?_ τ v g
  intro σ t w
  change σ 4 < width m (σ 0) at t
  change priced m (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) at w
  obtain ⟨a,b,_⟩ := ((priced_iff t).mp w).valid
  exact ⟨not_lt.mpr a,b,w.1⟩

#print axioms valid

end Internal
end Script

end OneY.WeakTR
