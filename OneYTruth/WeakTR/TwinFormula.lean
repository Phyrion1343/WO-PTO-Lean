import OneYTruth.WeakTR.TwinTerm

/-! A closed fragment of paired formulas. Each constructor caches both interpretations and its purity certificate. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

structure Claim (B : Source.Structure N R O) (P : (ℕ → ℕ) → Prop) (U : (ℕ → N) → Prop) where
  code : Fml
  pure : code.Pure
  left : ∀ σ, code.Real standard (fun _ => False) σ ↔ P σ
  right : ∀ σ, code.Real B.test (fun _ => False) σ ↔ U σ

variable {f k : (ℕ → ℕ) → ℕ} {g l : (ℕ → N) → N}
variable {P Q : (ℕ → ℕ) → Prop} {U V : (ℕ → N) → Prop}

def Claim.not (a : Claim B P U) : Claim B (fun σ => ¬P σ) (fun σ => ¬U σ) where
  code := a.code.neg
  pure := a.pure
  left σ := not_congr (a.left σ)
  right σ := not_congr (a.right σ)

def Claim.and (a : Claim B P U) (b : Claim B Q V) :
    Claim B (fun σ => P σ ∧ Q σ) (fun σ => U σ ∧ V σ) where
  code := a.code.and b.code
  pure := ⟨a.pure,b.pure⟩
  left σ := and_congr (a.left σ) (b.left σ)
  right σ := and_congr (a.right σ) (b.right σ)

def Claim.or (a : Claim B P U) (b : Claim B Q V) :
    Claim B (fun σ => P σ ∨ Q σ) (fun σ => U σ ∨ V σ) where
  code := alt a.code b.code
  pure := ⟨a.pure,b.pure⟩
  left σ := (real_alt _ _ σ).trans (or_congr (a.left σ) (b.left σ))
  right σ := (real_alt _ _ σ).trans (or_congr (a.right σ) (b.right σ))

def Claim.imp (a : Claim B P U) (b : Claim B Q V) :
    Claim B (fun σ => P σ → Q σ) (fun σ => U σ → V σ) where
  code := arr a.code b.code
  pure := ⟨a.pure,b.pure⟩
  left σ := (real_arr _ _ σ).trans (imp_congr (a.left σ) (b.left σ))
  right σ := (real_arr _ _ σ).trans (imp_congr (a.right σ) (b.right σ))

def Claim.all (a : Claim B P U) (i : Fin 24) :
    Claim B (fun σ => ∀ x, P (Function.update σ i.val x))
      (fun σ => ∀ x, U (Function.update σ i.val x)) where
  code := all' i.val a.code
  pure := a.pure
  left σ := (real_all _ _ σ).trans (forall_congr' (fun _ => a.left _))
  right σ := (real_all _ _ σ).trans (forall_congr' (fun _ => a.right _))

def Claim.ex (a : Claim B P U) (i : Fin 24) :
    Claim B (fun σ => ∃ x, P (Function.update σ i.val x))
      (fun σ => ∃ x, U (Function.update σ i.val x)) where
  code := .ex i.val a.code
  pure := a.pure
  left σ := by rw [Fml.Real]; exact exists_congr fun _ => a.left _
  right σ := by rw [Fml.Real]; exact exists_congr fun _ => a.right _

def TermAt.eq (p : TermAt B f g) (q : TermAt B k l) :
    Claim B (fun σ => f σ = k σ) (fun σ => g σ = l σ) where
  code := .ex 24 ((p.code 24 25).and (q.code 24 25))
  pure := ⟨p.pure _ _,q.pure _ _⟩
  left σ := by simp (disch := decide) [Real,p.left,q.left,p.lfix,q.lfix]
  right σ := by simp (disch := decide) [Real,p.right,q.right,p.rfix,q.rfix]

def TermAt.rel (p : TermAt B f g) (q : TermAt B k l) (i : ℕ) :
    Claim B (fun σ => standard i (f σ) (k σ)) (fun σ => B.test i (g σ) (l σ)) where
  code := .ex 24 (.ex 25 ((p.code 24 26).and ((q.code 25 26).and (.rel i 24 25))))
  pure := ⟨p.pure _ _,q.pure _ _,trivial⟩
  left σ := by simp (disch := decide) [Real,p.left,q.left,p.lfix,q.lfix]
  right σ := by simp (disch := decide) [Real,p.right,q.right,p.rfix,q.rfix]

include h in
theorem Claim.send (a : Claim B P U) (r : ∀ σ, P σ) (τ : ℕ → N) : U τ :=
  (a.right τ).mp ((h.transfer (fun _ => False)).truth a.code a.pure
    (fun σ => (a.left σ).mpr (r σ)) τ)

#print axioms Claim.send

end Internal
end Script

end OneY.WeakTR
