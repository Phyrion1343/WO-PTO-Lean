import OneYTruth.WeakTR.FrameCode

/-! Lift virtual parents, successive cuts, endpoints and the projection from a newly inserted interval to arithmetic models. -/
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

noncomputable def frameQuery (m z w : ℕ) :=
  legAt m z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2 w.unpair.1 = some w.unpair.2

theorem frameQuery_pr (m : ℕ) : PrimrecRel (frameQuery m) := by
  have t := Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have u := Primrec.unpair.comp (Primrec.snd.comp t)
  exact Primrec.eq.comp (legAt_pr m (Primrec.fst.comp t) (Primrec.fst.comp u) (Primrec.snd.comp u)
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

noncomputable def legIndex (m : ℕ) :=
  (standard_names (frameQuery m) (PrimrecPred.computablePred (frameQuery_pr m)).to_re).choose
def Leg (A : Source.Numbers B) (m : ℕ) (i r a x y : N) :=
  B.test (legIndex m) (A.raw.pair i (A.raw.pair r a)) (A.raw.pair x y)

noncomputable def TermAt.leg (j : TermAt B f g) (r : TermAt B k l)
    (a : TermAt B r₀ r₁) (x : TermAt B p₀ p₁) (y : TermAt B q₀ q₁)
    (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => legAt m (f σ) (k σ) (r₀ σ) (p₀ σ) = some (q₀ σ))
      (fun σ => Leg A m (g σ) (l σ) (r₁ σ) (p₁ σ) (q₁ σ)) := by
  have c : standard (legIndex m) = frameQuery m :=
    (standard_names _ (PrimrecPred.computablePred (frameQuery_pr m)).to_re).choose_spec
  simpa only [c,frameQuery,Leg,Nat.unpair_pair] using
    (j.zip (r.zip a A) A).rel (x.zip y A) (legIndex m)


noncomputable def stopNo (m : ℕ) := build₂ h (stop_pr m)
noncomputable def gateNo (m : ℕ) := build₂ h (gate_pr m)

def back (d u z : ℕ) := (d+1)+(z-(u+1))
def backPair (v z : ℕ) := back v.unpair.1 v.unpair.2 z
theorem back_pr : Primrec₂ backPair :=
  Primrec₂.mk (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
    (Primrec.nat_sub.comp Primrec.snd
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))))

noncomputable def backNo := build₂ h back_pr
noncomputable def project (A : Source.Numbers B) (d u z : N) :=
  (backNo h).eval A (A.raw.pair d u) z

noncomputable def TermAt.project (d : TermAt B f g) (u : TermAt B k l)
    (z : TermAt B p₀ p₁) (A : Source.Numbers B) :
    TermAt B (fun σ => back (f σ) (k σ) (p₀ σ))
      (fun σ => Internal.project h A (g σ) (l σ) (p₁ σ)) := by
  simpa only [backPair,Nat.unpair_pair,Internal.project] using
    (d.zip u A).call z (backNo h) A

#print axioms TermAt.leg
#print axioms TermAt.project

end Internal
end Script

end OneY.WeakTR
