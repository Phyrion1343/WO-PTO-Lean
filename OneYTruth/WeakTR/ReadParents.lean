import OneYTruth.WeakTR.ReadColumns

/-! The actual row parent, encoded by a binary relation on pairs. Positive rows never point to a tip of value two. -/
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
variable {P Q : (ℕ → ℕ) → Prop} {U V : (ℕ → N) → Prop}

def family (m i j : ℕ) :=
  atPar m i.unpair.1 i.unpair.2 j.unpair.1 = some j.unpair.2

theorem family_pr (m : ℕ) : PrimrecRel (family m) :=
  Primrec.eq.comp (atPar_pr m (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

noncomputable def familyIndex (m : ℕ) :=
  (standard_names (family m) (PrimrecPred.computablePred (family_pr m)).to_re).choose
def Parent (A : Source.Numbers B) (m : ℕ) (i r x y : N) :=
  B.test (familyIndex m) (A.raw.pair i r) (A.raw.pair x y)

variable {p₀ q₀ : (ℕ → ℕ) → ℕ} {p₁ q₁ : (ℕ → N) → N}

noncomputable def TermAt.parent (j : TermAt B f g) (r : TermAt B k l)
    (x : TermAt B p₀ p₁) (y : TermAt B q₀ q₁) (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => atPar m (f σ) (k σ) (p₀ σ) = some (q₀ σ))
      (fun σ => Parent A m (g σ) (l σ) (p₁ σ) (q₁ σ)) := by
  have c : standard (familyIndex m) = family m :=
    (standard_names _ (PrimrecPred.computablePred (family_pr m)).to_re).choose_spec
  simpa only [c,family,Parent,Nat.unpair_pair] using (j.zip r A).rel (x.zip y A) (familyIndex m)

theorem bounds (m : ℕ) (i r x y : N) (v : B.test lessIndex x ((widthNo h m).app i))
    (e : Parent A m i r x y) :
    B.test lessIndex y x ∧ B.test lessIndex r ((heightNo h m).eval A i x) ∧
    ¬B.test lessIndex ((heightNo h m).eval A i y) r ∧
    (B.test lessIndex A.raw.zero r → (topNo h m).eval A i y = atNum A 1) := by
  let j := variableAt B 0
  let k := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let D := (p.lt (j.use (widthNo h m))).imp ((j.parent k p q A m).imp
    ((q.lt p).and ((k.lt (j.call p (heightNo h m) A)).and
      (((j.call q (heightNo h m) A).lt k).not.and
        (((nullAt A).lt k).imp ((j.call q (topNo h m) A).eq (constAt A 1)))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then r else if n = 2 then x else y
  refine D.send h ?_ τ v e
  intro σ t w
  change σ 2 < width m (σ 0) at t
  change atPar m (σ 0) (σ 1) (σ 2) = some (σ 3) at w
  rw [atPar_eq t] at w
  have a : anc (expr m (σ 0)) (σ 1) (σ 3) (σ 2) := .direct w
  have b := a.lt.trans t
  refine ⟨a.lt,?_,?_,fun l => ?_⟩
  · exact (floor_le a).2.trans_eq (atHeight_eq t).symm
  · exact not_lt.mpr ((floor_le a).1.trans_eq (atHeight_eq b).symm)
  exact (atTop_eq b).trans ((shape m _).target _ _ _ l t w)

#print axioms bounds

end Internal
end Script

end OneY.WeakTR
