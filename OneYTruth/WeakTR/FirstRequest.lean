import OneYTruth.WeakTR.OpenGate

/-! Allocate two actual launch columns at high price and return a qualified child to the first. -/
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

variable {L M X Y : RealName} {m : ℕ}

variable {E : Diagram} {R U : Vault}

variable {e : Entry}

theorem initialRequest (d : Usable w.word e w.stop) (h : E.ok e.z) (t : (indAll P E).Has w)
    (m : Reserve w p (n+2) w.stop) (l : ht w.word e.T < p.cost w.word)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop →
      ∀ c, Child P k (E.map f) j v c (f e.T) v.stop → Win P v) : Win P w := by
  obtain ⟨v,b,z,o⟩ := m.space Set.Subset.rfl
  have L : 13 < p.cost w.word := (d.high.trans (full_lt d.main)).trans l
  have T : (indAll P E).Has v := t.cross z.second (by rw [ind_cost]; omega)
  have u := z.first.entry d l
  have b₀ := z.path 13 L
  have q : Return P k E j v e.T b := fun _ _ a =>
    body _ _ ⟨v,b,z.first,a⟩ ((z.left.less (Nat.le_succ _)).run a)
  have r : p.At w.word w.stop := by
    rcases m with ⟨_,_,s,_⟩|⟨_,_,s⟩ <;> exact s.atEnd
  rw [r.agree z.second.same le_rfl] at L
  obtain ⟨s,c,y,k₀⟩ := z.right.space Set.Subset.rfl
  have T₀ : (indAll P E).Has s := T.cross y.second (by rw [ind_cost]; omega)
  apply Win.back _ z.step o
  apply Win.back _ y.step k₀
  exact firstTest (u.keep y.second.same b₀.lt) (y.second.into b₀ L)
    (down (y.first.into b₀ L) (Nat.zero_le _))
    (y.path 0 (Nat.zero_lt_of_lt L)).lt h T₀ (q.back (y.second.image b₀.lt))

#print axioms initialRequest

end

end Value

end Run

end OneY.WeakTR
