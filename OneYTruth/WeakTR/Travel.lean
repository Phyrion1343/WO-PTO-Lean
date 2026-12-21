import OneYTruth.WeakTR.Connectives

/-! A finite succession of shifts at a fixed depth. No closure under a change of price is postulated. -/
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

inductive Travel : World → ℕ → ℕ → World → (ℕ → ℕ) → Prop where
  | one {w v : World} {a D : ℕ} {f : ℕ → ℕ} : Shift w a D v f → Travel w a D v f
  | comp {w v u : World} {a D : ℕ} {f g : ℕ → ℕ} : Travel w a D v f → Travel v (f a) D u g → Travel w a D u (g ∘ f)

theorem Travel.mono (l : Travel w a D v f) : StrictMono f := by
  induction l with
  | one e => exact e.mono
  | comp _ _ i j => exact j.comp i

theorem Travel.higher (l : Travel w a D v f) : f w.stop ≤ v.stop := by
  induction l with
  | one e => exact e.higher
  | comp _ h i j => exact (h.mono.monotone i).trans j

theorem Travel.image (l : Travel w a D v f) (u : x < w.stop) : Image w x v f := by
  induction l generalizing x with
  | one e => exact e.image u
  | comp e _ i j => exact (i u).comp (j ((e.mono u).trans_le e.higher))

theorem Safe.travel (h : Safe w a σ) (l : Travel w a D v f) : Safe v (f a) (lift f σ) := by
  induction l generalizing σ with
  | one e => exact h.advance e
  | comp _ _ i j => rw [← Store.compose]; exact j (i h)

theorem Owns.travel (z : Owns P w σ δ φ) (h : Safe w a σ) (b : φ.shape.depth ≤ D)
    (l : Travel w a D v f) : Owns P v (lift f σ) δ φ := by
  induction l generalizing σ with
  | one e => exact z.move h b e
  | comp e _ i j => rw [← Store.compose]; exact j (i z h b) (h.travel e) b

theorem Holds.travel (z : Holds P w σ Γ) (h : Safe w a σ) (b : Short D Γ)
    (l : Travel w a D v f) : Holds P v (lift f σ) Γ :=
  fun _ e => (z _ e).travel (h.sub _) (b _ e) l

theorem Fuel.spend (c : Fuel a (D+1) n w) (i : ℕ) : Fuel a D i w := by
  unfold Fuel Charge at c
  rw [show 2*(D+1)+2 = 2*D+2+1+1 by omega] at c
  exact (Reserve.start (p:=(Charge a D).up) c 0).start i

theorem Fuel.weaken (c : Fuel a D n w) (t : k ≤ D) : Fuel a k n w := by
  induction t with
  | refl => exact c
  | step _ ih => exact ih (c.spend n)

theorem depth_left (e : (F.imp φ ψ).shape.depth ≤ D) : φ.shape.depth ≤ D :=
  (le_max_left _ _).trans (Nat.le_of_succ_le e)

theorem depth_right (e : (F.imp φ ψ).shape.depth ≤ D) : ψ.shape.depth ≤ D :=
  (le_max_right _ _).trans (Nat.le_of_succ_le e)

theorem depth_body (e : (F.all S i φ).shape.depth ≤ D) : φ.shape.depth ≤ D :=
  Nat.le_of_succ_le e

theorem Owns.bothY (d : Owns P w σ true (φ.both ψ))
    (h : Safe w a σ) (p : Fuel a D (n+3) w) (b : (φ.both ψ).shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) true φ → Owns P v (lift f σ) true ψ → Win P v) : Win P w := by
  apply Owns.flipY (φ:=φ.imp ψ.neg) d h p b
  intro v f m r t
  have v₁ := h.advance m
  have e := depth_left (φ:=φ.imp ψ.neg) (ψ:=F.bot) b
  apply t.deny v₁ r e
  intro u g l q x y
  apply Owns.flipN (φ:=ψ) y (v₁.advance l) q (depth_right e)
  intro o j z c k
  apply rest o _ (.comp (.one m) (.comp (.one l) (.one z))) c
  · rw [← Store.compose,← Store.compose]; exact x.move (v₁.advance l) (depth_left e) z
  rw [← Store.compose,← Store.compose]; exact k

#print axioms Owns.bothY
#print axioms Fuel.spend

end

end Value

end Run

end OneY.WeakTR
