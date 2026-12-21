import OneYTruth.WeakTR.Span

/-! Henkin choice for a single real or numerical premise. A failed first choice supplies an actual witness for the second attempt. -/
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

def pickForm (S : Kind) (i : ℕ) (φ : Source.Form) := φ.imp (.all S i φ)

theorem pick_smaller (l : (pickForm S i φ).shape.depth ≤ D) : φ.shape.depth ≤ D :=
  depth_left (ψ:=.all S i φ) l

theorem pick_larger (l : (pickForm S i φ).shape.depth ≤ D) :
    (F.all S i φ).shape.depth ≤ D := depth_right (φ:=φ) l

theorem tryReal (h : Safe w a σ) (l : (pickForm .set i φ).shape.depth ≤ D)
    (c : Fuel a D (n+5) w)
    (next : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ X : RealName, X.ok v.stop →
      Owns P v (putR (lift f σ) i X) true (pickForm .set i φ) → Win P v) : Win P w := by
  have k := h.real i (RealName.present _)
  apply Value.split k c l
  · intro v f e r u
    rw [liftR,RealName.fixed] at u
    exact next v f (.one e) (r.lower (by omega)) _ (RealName.present _) u
  intro v f e r u
  apply Owns.deny (φ:=φ) (ψ:=.all .set i φ) u (k.advance e) r l
  intro v₁ g e₁ r₁ _ u₁
  have h₁ := (h.advance e).advance e₁
  rw [liftR,liftR] at u₁
  unfold Owns at u₁
  rw [put_real] at u₁
  apply Owns.denyReal (i:=i) (φ:=φ) u₁ h₁ r₁ (pick_larger l)
  intro v₂ j e₂ r₂ X o d
  have h₂ := (h₁.advance e₂).real i o
  apply Value.split h₂ r₂ l
  · intro v₃ m e₃ r₃ u₃
    apply next v₃ _ (.comp (.comp (.comp (.one e) (.one e₁)) (.one e₂)) (.one e₃))
      (r₃.lower (Nat.le_succ _)) (X.map m) (RealName.sort.later (RealName.sort.shift o e₃.mono) e₃.higher)
    rw [← Store.compose,← Store.compose,← Store.compose,← liftR]
    exact u₃
  intro v₃ m e₃ r₃ u₃
  apply Owns.deny (φ:=φ) (ψ:=.all .set i φ) u₃ (h₂.advance e₃) r₃ l
  intro v₄ j' e₄ _ u₄ _
  exact ((d.move h₂ (pick_smaller l) e₃).move (h₂.advance e₃) (pick_smaller l) e₄).contra u₄

theorem tryNum (h : Safe w a σ) (l : (pickForm .num i φ).shape.depth ≤ D)
    (c : Fuel a D (n+5) w)
    (next : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ j, Owns P v (putN (lift f σ) i j) true (pickForm .num i φ) → Win P v) : Win P w := by
  have k := h.num i 0
  apply Value.split k c l
  · intro v f e r u
    exact next v f (.one e) (r.lower (by omega)) _ u
  intro v f e r u
  apply Owns.deny (φ:=φ) (ψ:=.all .num i φ) u (k.advance e) r l
  intro v₁ g e₁ r₁ _ u₁
  have h₁ := (h.advance e).advance e₁
  rw [liftN,liftN] at u₁
  unfold Owns at u₁
  rw [put_num] at u₁
  apply Owns.denyNum (i:=i) (φ:=φ) u₁ h₁ r₁ (pick_larger l)
  intro v₂ j e₂ r₂ y d
  have h₂ := (h₁.advance e₂).num i y
  apply Value.split h₂ r₂ l
  · intro v₃ m e₃ r₃ u₃
    apply next v₃ _ (.comp (.comp (.comp (.one e) (.one e₁)) (.one e₂)) (.one e₃))
      (r₃.lower (Nat.le_succ _)) y
    rw [← Store.compose,← Store.compose,← Store.compose]
    exact u₃
  intro v₃ m e₃ r₃ u₃
  apply Owns.deny (φ:=φ) (ψ:=.all .num i φ) u₃ (h₂.advance e₃) r₃ l
  intro v₄ j' e₄ _ u₄ _
  exact ((d.move h₂ (pick_smaller l) e₃).move (h₂.advance e₃) (pick_smaller l) e₄).contra u₄

#print axioms tryReal
#print axioms tryNum

end

end Value

end Run

end OneY.WeakTR
