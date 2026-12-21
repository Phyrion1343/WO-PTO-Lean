import OneYTruth.WeakTR.Embedded

/-! An encoded implication can be used by a counterexample to its conclusion. -/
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

theorem Owns.badR (d : Owns P w σ false (univ .set i φ)) (h : Safe w a σ)
    (p : Fuel a D (n+7) w) (b : (univ .set i φ).shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ X : RealName, X.ok v.stop → Owns P v (putR (lift f σ) i X) false φ → Win P v) :
    Win P w := by
  have t := neg_depth (φ:=(F.all .set i φ.neg.neg).neg) b
  apply Owns.absolve (φ:=.all .set i φ.neg.neg) d h p b
  intro v f m r g
  apply g.denyReal (h.travel m) r (neg_depth t)
  intro u j l q X aX z
  apply Owns.absolve (φ:=φ) z (((h.travel m).advance l).real i aX) q (depth_body (neg_depth t))
  intro o g s c y
  apply rest o _ (.comp (.comp m (.one l)) s) c (X.map g)
    (RealName.sort.later (RealName.sort.shift aX s.mono) s.higher)
  rw [← Store.compose,← Store.compose,← liftR]; exact y

theorem Owns.badImpl (d : Owns P w σ false (impl φ ψ)) (h : Safe w a σ)
    (p : Fuel a D (n+6) w) (b : (impl φ ψ).shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) true φ → Owns P v (lift f σ) false ψ → Win P v) : Win P w := by
  have b₁ := neg_depth (φ:=φ.both ψ.neg) b
  apply Owns.flipN (φ:=φ.both ψ.neg) d h p b
  intro v f m r t
  apply t.bothY (h.advance m) r b₁
  intro u g l q x y
  have l₁ := (h.advance m).travel l
  apply Owns.flipY (φ:=ψ) y l₁ (by exact q) (both_depth b₁).2
  intro o j k c z
  apply rest o _ (.comp (.comp (.one m) l) (.one k)) (c.lower (Nat.le_succ _))
  · rw [← Store.compose,← Store.compose]; exact x.move l₁ (both_depth b₁).1 k
  rw [← Store.compose,← Store.compose]; exact z

theorem Owns.backImpl (d : Owns P w σ true (impl φ ψ)) (y : Owns P w σ false ψ)
    (h : Safe w a σ) (p : Fuel a D (n+8) w) (b : (impl φ ψ).shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) false φ → Win P v) : Win P w := by
  have e := neg_depth (φ:=φ.imp ψ.neg.neg) (neg_depth b)
  apply Owns.absolve (φ:=φ.imp ψ.neg.neg) d h p b
  intro v f m r t
  have h₁ := h.travel m
  apply Value.split h₁ r (depth_left e)
  · intro u g l q x
    apply Value.split (h₁.advance l) q (depth_right e)
    · intro o j k c z
      apply Owns.absolve (φ:=ψ) z ((h₁.advance l).advance k) c (depth_right e)
      intro o' j' k' _ z'
      have r' := y.travel h (impl_depth b).2 (m.comp ((Travel.one l).comp ((Travel.one k).comp k')))
      rw [← Store.compose,← Store.compose,← Store.compose] at r'
      exact r'.contra z'
    intro o j k _ z
    exact ((t.move h₁ e l).move (h₁.advance l) e k).arrow (x.move (h₁.advance l) (depth_left e) k) z
  intro u g l q x
  apply rest u _ (m.comp (.one l)) (q.lower (by omega))
  rw [← Store.compose]; exact x

#print axioms Owns.badImpl
#print axioms Owns.backImpl

end

end Value

end Run

end OneY.WeakTR
