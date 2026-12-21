import OneYTruth.WeakTR.Post

/-! Either direction of a failed equivalence supplies conflicting arguments in the same store. -/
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

theorem Owns.bothN (d : Owns P w σ false (φ.both ψ)) (h : Safe w a σ)
    (p : Fuel a D (n+5) w) (b : (φ.both ψ).shape.depth ≤ D)
    (left : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) false φ → Win P v)
    (right : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) false ψ → Win P v) : Win P w := by
  have b₁ := neg_depth (φ:=φ.imp ψ.neg) b
  apply Owns.flipN (φ:=φ.imp ψ.neg) d h p b
  intro v f m r t
  have h₁ := h.advance m
  apply Value.split h₁ r (depth_left b₁)
  · intro u g l q x
    have h₂ := h₁.advance l
    apply Owns.fwd (t.move h₁ b₁ l) x h₂ q b₁
    intro o j k c y
    apply Owns.flipY (φ:=ψ) y (h₂.advance k) c (depth_right b₁)
    intro v' f' t' r' e
    apply right v' _ (.comp (.comp (.comp (.one m) (.one l)) (.one k)) (.one t')) (r'.lower (Nat.le_succ _))
    rw [← Store.compose,← Store.compose,← Store.compose]; exact e
  intro u g l q x
  apply left u _ (.comp (.one m) (.one l)) (q.lower (by omega))
  rw [← Store.compose]; exact x

theorem Owns.iffN (d : Owns P w σ false (φ.iff ψ)) (h : Safe w a σ)
    (p : Fuel a D (n+6) w) (b : (φ.iff ψ).shape.depth ≤ D)
    (left : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) true φ → Owns P v (lift f σ) false ψ → Win P v)
    (right : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) true ψ → Owns P v (lift f σ) false φ → Win P v) : Win P w := by
  apply Owns.bothN (φ:=φ.imp ψ) (ψ:=ψ.imp φ) d h p b
  · intro v f t r x
    apply x.deny (h.travel t) r (both_depth b).1
    intro u g l q y z
    apply left u _ (t.comp (.one l)) q <;> rw [← Store.compose] <;> assumption
  intro v f t r x
  apply x.deny (h.travel t) r (both_depth b).2
  intro u g l q y z
  apply right u _ (t.comp (.one l)) q <;> rw [← Store.compose] <;> assumption

theorem suppliesMem (P : Presentation) (x y X : ℕ) :
    Supplies P ((equ x y).imp ((bit x X).iff (bit y X))) := by
  refine ⟨7,((equ x y).imp ((bit x X).iff (bit y X))).shape.depth,?_⟩
  intro D b w a σ h c d
  apply d.deny h c b
  intro v f m r t k
  by_cases e : Win P v
  · exact e
  have z : σ.num x = σ.num y := Claim.pos.mp (Owns.truth e t)
  apply Owns.iffN (φ:=bit x X) (ψ:=bit y X) k (h.advance m) r (depth_right b)
  · intro o g _ _ k₁ k₂
    change (((lift g (lift f σ)).real X).get (σ.num x)).Has o at k₁
    rw [z] at k₁; exact k₂.contra k₁
  intro o g _ _ k₁ k₂
  change (((lift g (lift f σ)).real X).get (σ.num y)).Has o at k₁
  rw [← z] at k₁; exact k₂.contra k₁

#print axioms suppliesMem

end

end Value

end Run

end OneY.WeakTR
