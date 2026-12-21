import OneYTruth.WeakTR.Challenge

/-! Negative occurrences of a universal receive a name in the current copy, not in the parent copy. -/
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

theorem Owns.denyNum (d : Owns P w σ false (.all .num i φ))
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.all .num i φ).shape.depth ≤ D)
    (body : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      ∀ y, Owns P v (putN (lift f σ) i y) false φ → Win P v) : Win P w := by
  have e := h.fits P true b
  apply bind_all p (bound_num (label P φ) h.1 i) e.2.1 e.2.2
  · intro v f t r j _ x
    exact body v f (.inl t) (pay_map r) j x
  intro v m _ g
  have t := d.move h b (.inr ⟨rfl,m⟩ : Shift w a D v id)
  rw [Store.ident] at t
  exact t.contra g

theorem Owns.denyReal (d : Owns P w σ false (.all .set i φ))
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.all .set i φ).shape.depth ≤ D)
    (body : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      ∀ Y, RealName.ok v.stop Y → Owns P v (putR (lift f σ) i Y) false φ → Win P v) :
    Win P w := by
  have e := h.fits P true b
  apply bind_all p (bound_real (label P φ) h.1 i) e.2.1 e.2.2
  · intro v f t r j o x
    exact body v f (.inl t) (pay_map r) j o x
  intro v m _ g
  have t := d.move h b (.inr ⟨rfl,m⟩ : Shift w a D v id)
  rw [Store.ident] at t
  exact t.contra g

theorem Owns.atNum (d : Owns P w σ true (.all .num i φ))
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.all .num i φ).shape.depth ≤ D)
    (y : ℕ) (body : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      Owns P v (putN (lift f σ) i y) true φ → Win P v) : Win P w := by
  apply Value.split (h.num i y) p (Nat.le_of_succ_le (show φ.shape.depth + 1 ≤ D from b)) body
  intro v f t _ k
  exact (d.move h b t).num y k

theorem Owns.atReal (d : Owns P w σ true (.all .set i φ))
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.all .set i φ).shape.depth ≤ D)
    (Y : RealName) (z : Y.ok w.stop) (body : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      Owns P v (putR (lift f σ) i (Y.map f)) true φ → Win P v) : Win P w := by
  apply Value.split (h.real i z) p (Nat.le_of_succ_le (show φ.shape.depth + 1 ≤ D from b))
  · intro v f t r k
    rw [liftR] at k
    exact body v f t r k
  intro v f t _ k
  rw [liftR] at k
  exact (d.move h b t).real (RealName.sort.later (RealName.sort.shift z t.mono) t.higher) k

#print axioms Owns.denyNum
#print axioms Owns.atReal

end

end Value

end Run

end OneY.WeakTR
