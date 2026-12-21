import OneYTruth.WeakTR.UpperNumbers

/-! Elimination rules with explicit continuations for the derived connectives. -/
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

theorem Owns.fwd (d : Owns P w σ true (.imp φ ψ)) (u : Owns P w σ true φ)
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.imp φ ψ).shape.depth ≤ D)
    (rest : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) true ψ → Win P v) : Win P w := by
  have e : max φ.shape.depth ψ.shape.depth+1 ≤ D := b
  apply Value.split h p (by omega) rest
  intro v f m _ k
  exact (d.move h b m).arrow (u.move h (by omega) m) k

theorem Owns.bwd (d : Owns P w σ true (.imp φ ψ)) (u : Owns P w σ false ψ)
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.imp φ ψ).shape.depth ≤ D)
    (rest : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) false φ → Win P v) : Win P w := by
  have e : max φ.shape.depth ψ.shape.depth+1 ≤ D := b
  apply Value.split (φ:=φ) h p (by omega) _ rest
  intro v f m _ k
  exact (d.move h b m).arrow k (u.move h (by omega) m)

theorem Owns.flipN (d : Owns P w σ false φ.neg)
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : φ.neg.shape.depth ≤ D)
    (rest : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) true φ → Win P v) : Win P w :=
  Owns.deny (φ:=φ) (ψ:=F.bot) d h p b (fun v f m r e _ => rest v f m r e)

theorem Owns.flipY (d : Owns P w σ true φ.neg)
    (h : Safe w a σ) (p : Fuel a D (n+2) w) (b : φ.neg.shape.depth ≤ D)
    (rest : ∀ v f, Shift w a D v f → Fuel (f a) D (n+1) v →
      Owns P v (lift f σ) false φ → Win P v) : Win P w := by
  have e : max φ.shape.depth (F.bot : Source.Form).shape.depth+1 ≤ D := b
  apply Value.split (φ:=φ) h p (by omega) _ rest
  intro v f m r t
  apply Owns.fwd (ψ:=F.bot) (d.move h b m) t (h.advance m) r b
  exact fun _ _ _ _ k => noBottom k


end

end Value

end Run

end OneY.WeakTR
