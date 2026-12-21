import OneYTruth.WeakTR.ReadParents

/-! A model can determine whether a payment is horizontal or raises the whole cone. The ordinary payment is at its exact top row. -/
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

def paid (m i j : ℕ) := atRoot m i = some (j.unpair.1,j.unpair.2.unpair.1,j.unpair.2.unpair.2)

theorem paid_pr (m : ℕ) : PrimrecRel (paid m) := by
  have b := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  have r := Primrec.unpair.comp (Primrec.snd.comp b)
  exact Primrec.eq.comp ((atRoot_pr m).comp Primrec.fst)
    (Primrec.option_some.comp ((Primrec.fst.comp b).pair r))

noncomputable def payIndex (m : ℕ) :=
  (standard_names (paid m) (PrimrecPred.computablePred (paid_pr m)).to_re).choose
def Pays (A : Source.Numbers B) (m : ℕ) (i k r x : N) :=
  B.test (payIndex m) i (A.raw.pair k (A.raw.pair r x))

variable {p₀ q₀ : (ℕ → ℕ) → ℕ} {p₁ q₁ : (ℕ → N) → N}
noncomputable def TermAt.pays (j : TermAt B f g) (u : TermAt B k l)
    (r : TermAt B p₀ p₁) (x : TermAt B q₀ q₁) (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => atRoot m (f σ) = some (k σ,p₀ σ,q₀ σ))
      (fun σ => Pays A m (g σ) (l σ) (p₁ σ) (q₁ σ)) := by
  have c : standard (payIndex m) = paid m :=
    (standard_names _ (PrimrecPred.computablePred (paid_pr m)).to_re).choose_spec
  simpa only [c,paid,Pays,Nat.unpair_pair] using j.rel (u.zip (r.zip x A) A) (payIndex m)

theorem ordinary (m : ℕ) (i x r c : N) (v : (widthNo h m).app i = A.raw.S x)
    (e : Pays A m i A.raw.zero r c) :
    B.test lessIndex c x ∧ Parent A m i r x c ∧
    (heightNo h m).eval A i x = A.raw.S r ∧
    ((topNo h m).eval A i c = atNum A 1 ∨ r = A.raw.zero) := by
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) p q A m).imp
    ((q.lt u).and ((j.parent p u q A m).and (((j.call u (heightNo h m) A).eq (p.succ A)).and
      (((j.call q (topNo h m) A).eq (constAt A 1)).or (p.eq (nullAt A)))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else if n = 2 then r else c
  refine D.send h ?_ τ v e
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (0,σ 2,σ 3) at w
  have a := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  have v : σ 1 < width m (σ 0) := by omega
  have y : σ 1 = last (expr m (σ 0)) := by unfold last; rw [← width,t]; omega
  have b := (cut_left a).trans_eq y.symm
  have c := (shape m _).toShape.regular a
  refine ⟨b,(atPar_eq v _).trans ?_,(atHeight_eq v).trans ?_,
    c.imp_left ((atTop_eq (b.trans v)).trans ·)⟩
  · exact y.symm ▸ a.1
  exact y.symm ▸ (shape m _).toShape.high a

#print axioms ordinary

end Internal
end Script

end OneY.WeakTR
