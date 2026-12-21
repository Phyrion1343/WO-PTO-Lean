import OneYTruth.WeakTR.Travel

/-! The arithmetic embedding uses only negation, conjunction and existential quantification. These macros keep the actual encoding. -/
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

def univ (S : Kind) (i : ℕ) (φ : Source.Form) : Source.Form := (F.ex S i φ.neg).neg
def impl (φ ψ : Source.Form) : Source.Form := (φ.both ψ.neg).neg

theorem neg_depth (e : φ.neg.shape.depth ≤ D) : φ.shape.depth ≤ D :=
  depth_left (ψ:=F.bot) e

theorem both_depth (e : (φ.both ψ).shape.depth ≤ D) :
    φ.shape.depth ≤ D ∧ ψ.shape.depth ≤ D :=
  have b := neg_depth (φ:=φ.imp ψ.neg) e
  ⟨depth_left b, neg_depth (depth_right b)⟩

theorem impl_depth (e : (impl φ ψ).shape.depth ≤ D) :
    φ.shape.depth ≤ D ∧ ψ.shape.depth ≤ D :=
  have b := both_depth (φ:=φ) (ψ:=ψ.neg) (neg_depth e)
  ⟨b.1,neg_depth b.2⟩

theorem univ_depth (e : (univ S i φ).shape.depth ≤ D) : φ.shape.depth ≤ D :=
  neg_depth (neg_depth (depth_body (neg_depth (neg_depth e))))

theorem Owns.absolve (d : Owns P w σ δ φ.neg.neg) (h : Safe w a σ)
    (p : Fuel a D (n+3) w) (b : φ.neg.neg.shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (lift f σ) δ φ → Win P v) : Win P w := by
  cases δ with
  | true =>
    apply Owns.flipY (φ:=φ.neg) d h p b
    intro v f m r t
    apply Owns.flipN (φ:=φ) t (h.advance m) r (neg_depth b)
    intro u g l q k
    apply rest u _ (.comp (.one m) (.one l)) (q.lower (Nat.le_succ _))
    rw [← Store.compose]; exact k
  | false =>
    apply Owns.flipN (φ:=φ.neg) d h p b
    intro v f m r t
    apply Owns.flipY (φ:=φ) t (h.advance m) r (neg_depth b)
    intro u g l q k
    apply rest u _ (.comp (.one m) (.one l)) (q.lower (Nat.le_succ _))
    rw [← Store.compose]; exact k

theorem Owns.useN (d : Owns P w σ true (univ .num i φ)) (h : Safe w a σ)
    (p : Fuel a D (n+7) w) (b : (univ .num i φ).shape.depth ≤ D)
    (k : ℕ) (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (putN (lift f σ) i k) true φ → Win P v) : Win P w := by
  have t := neg_depth (φ:=(F.all .num i φ.neg.neg).neg) b
  apply Owns.absolve (φ:=.all .num i φ.neg.neg) d h p b
  intro v f m r g
  apply g.atNum (h.travel m) r (neg_depth t) k
  intro u j l q z
  apply Owns.absolve (φ:=φ) z (((h.travel m).advance l).num i k) q (depth_body (neg_depth t))
  intro o g s c y
  apply rest o _ (.comp (.comp m (.one l)) s) c
  rw [← Store.compose,← Store.compose]; exact y

theorem Owns.badN (d : Owns P w σ false (univ .num i φ)) (h : Safe w a σ)
    (p : Fuel a D (n+7) w) (b : (univ .num i φ).shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ k, Owns P v (putN (lift f σ) i k) false φ → Win P v) : Win P w := by
  have t := neg_depth (φ:=(F.all .num i φ.neg.neg).neg) b
  apply Owns.absolve (φ:=.all .num i φ.neg.neg) d h p b
  intro v f m r g
  apply g.denyNum (h.travel m) r (neg_depth t)
  intro u j l q k z
  apply Owns.absolve (φ:=φ) z (((h.travel m).advance l).num i k) q (depth_body (neg_depth t))
  intro o g s c y
  apply rest o _ (.comp (.comp m (.one l)) s) c k
  rw [← Store.compose,← Store.compose]; exact y

#print axioms Owns.useN
#print axioms Owns.badN

end

end Value

end Run

end OneY.WeakTR
