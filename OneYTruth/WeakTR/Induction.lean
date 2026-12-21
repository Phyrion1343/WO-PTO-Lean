import OneYTruth.WeakTR.EncodedArrow

/-! A failure of natural induction repeatedly produces a strictly smaller natural. Only the first witness determines the finite spending bound. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

open Source.Book
variable {ρ : Env} {Γ H : Sheet} {S : Kind}

def belowNat : Source.Form := impl (tst ACA.lessIndex 1 0) (bit 1 0)
def previousNat : Source.Form := univ .num 1 belowNat
def nextNat : Source.Form := impl previousNat (bit 0 0)
def allSteps : Source.Form := univ .num 0 nextNat
def allBits : Source.Form := univ .num 0 (bit 0 0)
def inductionLaw : Source.Form := univ .set 0 (impl allSteps allBits)

def missing (P : Presentation) (w : World) (σ : Store) (i : ℕ) :=
  (recv P ((σ.real 0).get i)).Has w

theorem missing.move (m : missing P w σ i) (h : Safe w a σ) (t : Travel w a D v f) :
    missing P v (lift f σ) i := by
  have e : Owns P w (putN σ 0 i) false (bit 0 0) := by
    change (recv P ((σ.real 0).get (update σ.num 0 i 0))).Has w
    rw [update_self]; exact m
  have l : (bit 0 0).shape.depth ≤ D := Nat.zero_le _
  have r := e.travel (h.num _ _) l t
  change (recv P (((lift f σ).real 0).get (update σ.num 0 i 0))).Has v at r
  rw [update_self] at r
  exact r

theorem prev_read (l : ¬Win P w)
    (m : Owns P w (putN (putN σ 0 i) 1 j) true (tst ACA.lessIndex 1 0)) : j < i := by
  have e : ACA.standard ACA.lessIndex (update (update σ.num 0 i) 1 j 1)
      (update (update σ.num 0 i) 1 j 0) := Claim.pos.mp (Owns.truth l m)
  simpa [ACA.standard_less] using e

theorem descentNat (h : Safe w a σ) (b : allSteps.shape.depth ≤ D)
    (c : Fuel a D (28*(i+1)) w)
    (u : Owns P w σ true allSteps) (m : missing P w σ i) : Win P w := by
  induction i using Nat.strong_induction_on generalizing w a σ with
  | h i ih =>
    have r : nextNat.shape.depth ≤ D := univ_depth b
    have p : previousNat.shape.depth ≤ D := (impl_depth r).1
    have q : belowNat.shape.depth ≤ D := univ_depth p
    apply Owns.useN (φ:=nextNat) u h (c.lower (show 28*i+28 ≤ 28*(i+1) by omega)) b i
    intro v f t c₁ e
    have h₁ := h.travel t
    have d : Owns P v (putN (lift f σ) 0 i) false (bit 0 0) := by
      change (recv P (((lift f σ).real 0).get (update σ.num 0 i 0))).Has v
      rw [update_self]; exact m.move h t
    apply Owns.backImpl (φ:=previousNat) e d (h₁.num _ _) c₁ r
    intro v₂ g t₂ c₂ e₂
    have h₂ := h₁.travel t₂
    apply Owns.badN (φ:=belowNat) e₂ (h₂.num _ _) c₂ p
    intro v₃ j t₃ c₃ k e₃
    have h₃ := h₂.travel t₃
    apply Owns.badImpl (φ:=tst ACA.lessIndex 1 0) (ψ:=bit 1 0) e₃
      ((h₃.num _ _).num _ _) c₃ q
    intro v₄ k' t₄ c₄ x y
    by_cases win : Win P v₄
    · exact win
    have z := prev_read (σ:=lift k' (lift j (lift g (lift f σ)))) (i:=i) (j:=k) win x
    apply ih k z (h₃.travel t₄) (c₄.lower (by omega))
    · exact (((u.travel h b t).travel h₁ b t₂).travel h₂ b t₃).travel h₃ b t₄
    change (recv P (((lift k' (lift j (lift g (lift f σ)))).real 0).get
      (update (update σ.num 0 i) 1 k 1))).Has v₄ at y
    rw [update_self] at y
    exact y

theorem suppliesInd (P : Presentation) : Supplies P (F.numbers (ACA.Second.inductionOn ACA.lessIndex)) := by
  change Supplies P inductionLaw
  refine ⟨20,inductionLaw.shape.depth+1,?_⟩
  intro D b w a σ h c u
  have r : (impl allSteps allBits).shape.depth ≤ inductionLaw.shape.depth :=
    univ_depth (S:=.set) (i:=0) le_rfl
  apply Owns.badR (φ:=impl allSteps allBits) u h c (Nat.le_of_succ_le b)
  intro v f t c₁ X e d
  have h₁ := (h.travel t).real 0 e
  apply Owns.badImpl d h₁ c₁ (r.trans (Nat.le_of_succ_le b))
  intro v₂ g t₂ c₂ u₂ d₂
  have h₂ := h₁.travel t₂
  apply Owns.badN (φ:=bit 0 0) d₂ h₂ c₂ ((impl_depth r).2.trans (Nat.le_of_succ_le b))
  intro v₃ j t₃ c₃ k y
  apply descentNat (i:=k) (h₂.travel t₃) (impl_depth r).1 ((c₃.weaken b).spend _)
    (u₂.travel h₂ ((impl_depth r).1.trans (Nat.le_of_succ_le b)) t₃)
  let τ := lift j (lift g (putR (lift f σ) 0 X))
  change (recv P ((τ.real 0).get (update τ.num 0 k 0))).Has v₃ at y
  rw [update_self] at y
  exact y

#print axioms descentNat
#print axioms suppliesInd

end

end Value

end Run

end OneY.WeakTR
