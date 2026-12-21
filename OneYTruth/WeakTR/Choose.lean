import OneYTruth.WeakTR.ChoiceName

/-! Install the chosen name before the first still unused declaration, while keeping its implication. -/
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

theorem chooseReal (z : Span w a b x D σ) (l : (pickForm .set i φ).shape.depth ≤ D)
    (c : Fuel a D (n+6) w)
    (next : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ X : RealName, X.ok (f b) →
      Owns P v (putR (lift f σ) i X) true (pickForm .set i φ) → Win P v) : Win P w := by
  apply tryReal z.active l c
  intro v f h q X o d
  apply (z.travel h).receive q d rfl l
  intro u g r p e t y
  apply next u _ (h.comp (.one r)) p X (RealName.sort.later o e)
  rw [← Store.compose,t]
  exact y

theorem chooseNum (z : Span w a b x D σ) (l : (pickForm .num i φ).shape.depth ≤ D)
    (c : Fuel a D (n+6) w)
    (next : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ j, Owns P v (putN (lift f σ) i j) true (pickForm .num i φ) → Win P v) : Win P w := by
  apply tryNum z.active l (c.lower (Nat.le_succ _)) next

theorem Travel.news (h : Travel w a D v f) : w.known ⊆ v.known := by
  induction h with
  | one m => exact m.news
  | comp _ _ i j => exact i.trans j

theorem Initial.travel (h : Initial w σ) (l : Travel w a D v f) : Initial v (lift f σ) :=
  ⟨outside_lift h.1 f,l.news h.2⟩

theorem Travel.early (h : Travel w a D v f) (l : full w.word x a) (r : a < w.stop) :
    full v.word (f x) (f a) :=
  (h.image r).map.allRows l (Nat.lt_succ_self _)

theorem Travel.safe (h : Travel w a D v f) (l : full w.word x a) (r : a < w.stop) :
    Travel w x D v f := by
  induction h generalizing x with
  | one m => exact .one (m.downward l)
  | comp e t i j =>
    exact (i l r).comp (j (e.early l r) ((e.mono r).trans_le e.higher))

#print axioms chooseReal
#print axioms chooseNum

end

end Value

end Run

end OneY.WeakTR
