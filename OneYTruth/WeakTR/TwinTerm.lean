import OneYTruth.WeakTR.BinaryNames

/-! Terms with paired evaluations for simultaneous transfer of arithmetic facts and their parameterized instances. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

variable (A : Source.Numbers B)
structure TermAt (B : Source.Structure N R O) (f : (ℕ → ℕ) → ℕ) (g : (ℕ → N) → N) where
  code : ℕ → ℕ → Fml
  pure : ∀ i n, (code i n).Pure
  left : ∀ σ i n, i < n → 24 ≤ n →
    ((code i n).Real standard (fun _ => False) σ ↔ σ i = f σ)
  right : ∀ σ i n, i < n → 24 ≤ n →
    ((code i n).Real B.test (fun _ => False) σ ↔ σ i = g σ)
  lfix : ∀ σ n x, 24 ≤ n → f (Function.update σ n x) = f σ
  rfix : ∀ σ n x, 24 ≤ n → g (Function.update σ n x) = g σ

variable {f k : (ℕ → ℕ) → ℕ} {g l : (ℕ → N) → N}

def variableAt (B : Source.Structure N R O) (j : Fin 24) :
    TermAt B (fun σ => σ j.val) (fun σ => σ j.val) where
  code i _ := .eq i j.val
  pure _ _ := trivial
  left _ _ _ _ _ := Iff.rfl
  right _ _ _ _ _ := Iff.rfl
  lfix σ n x b := Function.update_of_ne (show j.val ≠ n by omega) x σ
  rfix σ n x b := Function.update_of_ne (show j.val ≠ n by omega) x σ

def TermAt.use {u : ℕ → ℕ} (p : TermAt B f g) (a : Fn B u) :
    TermAt B (fun σ => u (f σ)) (fun σ => a.app (g σ)) where
  code i n := .ex n ((p.code n (n+1)).and (.rel a.index n i))
  pure i n := by simp [Fml.Pure,p.pure]
  left σ i n t b := by
    simp (disch := omega) [Real,p.left,p.lfix,a.correct,Function.update_of_ne t.ne,eq_comm]
  right σ i n t b := by
    simp (disch := omega) [Real,p.right,p.rfix,a.interp,Function.update_of_ne t.ne,eq_comm]
  lfix σ n x b := congrArg u (p.lfix σ n x b)
  rfix σ n x b := congrArg _ (p.rfix σ n x b)

def TermAt.zip (p : TermAt B f g) (q : TermAt B k l) (A : Source.Numbers B) :
    TermAt B (fun σ => Nat.pair (f σ) (k σ)) (fun σ => A.raw.pair (g σ) (l σ)) where
  code i n := .ex n (.ex (n+1) ((p.code n (n+2)).and
    ((q.code (n+1) (n+2)).and (codePair n (n+1) i))))
  pure i n := by simp [codePair,Fml.Pure,p.pure,q.pure]
  left σ i n t b := by
    simp (disch := omega) [Real,p.left,q.left,p.lfix,q.lfix,pair_std,Function.update_of_ne]
  right σ i n t b := by
    simp (disch := omega) [Real,p.right,q.right,p.rfix,q.rfix,pair_eval A,Function.update_of_ne]
  lfix σ n x b := congrArg₂ Nat.pair (p.lfix σ n x b) (q.lfix σ n x b)
  rfix σ n x b := congrArg₂ _ (p.rfix σ n x b) (q.rfix σ n x b)

def TermAt.call {u : ℕ → ℕ → ℕ} (p : TermAt B f g) (q : TermAt B k l)
    (a : Program₂ B u) (A : Source.Numbers B) :
    TermAt B (fun σ => u (f σ) (k σ)) (fun σ => a.eval A (g σ) (l σ)) :=
  by simpa only [Nat.unpair_pair,Program₂.eval] using (p.zip q A).use a.value

end Internal
end Script

end OneY.WeakTR
