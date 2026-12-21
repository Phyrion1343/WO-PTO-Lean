import OneYTruth.WeakTR.ExactBook
import OneYTruth.WeakTR.LowRules

/-! At an unsuccessful state the atomic facts define a consistent named diagram. -/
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
open ACA (standard)

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

open Source.Book

theorem Owns.truth (l : ¬Win P w) {b : Prop}
    (h : (Signed P (Meaning.truth P b) δ).Has w) : Claim.Signed δ b := by
  classical
  cases δ with
  | true =>
    refine Claim.pos.mpr (Classical.byContradiction fun z => ?_)
    rw [Signed,Meaning.truth,if_neg z] at h
    exact l h.finish
  | false =>
    refine Claim.neg.mpr fun t => ?_
    rw [Signed,Meaning.truth,if_pos t] at h
    exact l (h.send trivial)

theorem Signed.read (l : ¬Win P w) (h : (Signed P A δ).Has w) :
    Claim.Signed δ (A.Has w) := by
  cases δ with
  | true => exact h
  | false => exact Claim.neg.mpr fun d => l (Has.send h d)

def diagram (_P : Presentation) (w : World) (σ : Store) : Diagram where
  eqN i j := σ.num i = σ.num j
  eqO _ _ := True
  lt _ _ := False
  test t i j := standard t (σ.num i) (σ.num j)
  mem i j := ((σ.real j).get (σ.num i)).Has w
  rel _ z u := ((σ.ord (z 0)).body id (σ.num (u.num 0)) (σ.real (u.real 0))).Has w

theorem atomic (l : ¬Win P w) {ρ : Env} {t : Atom 0 1 1}
    (a : Low (.atom t)) (h : Owns P w (σ.subst (Env.read ρ)) δ (.atom t)) :
    Claim.Signed δ ((diagram P w σ).atom (Env.read ρ) t) := by
  cases a with
  | bot | equ | tst => exact Owns.truth l h
  | bit | occ => exact Signed.read l h

def Holds (P : Presentation) (w : World) (σ : Store) (Γ : Sheet) :=
  ∀ t ∈ Γ, Owns P w (σ.subst (Env.read t.env)) t.sign t.form

def Short (D : ℕ) (Γ : Sheet) := ∀ t ∈ Γ, t.form.shape.depth ≤ D

variable {Γ H : Sheet} {ρ : Env}

theorem Holds.close (m : Holds P w σ Γ) (a : Clean Γ) (h : ¬ConsistentAtoms Γ) : Win P w := by
  by_contra l
  apply h
  refine ⟨diagram P w σ,Val.ident,?_⟩
  exact fun _ _ _ e => atomic l (a _ e) (m _ e)

theorem Holds.move (m : Holds P w σ Γ) (k : Safe w a σ) (t : Short D Γ)
    (e : Shift w a D v f) : Holds P v (lift f σ) Γ :=
  fun _ l => (m _ l).move (k.sub _) (t _ l) e

theorem Holds.add (m : Holds P w σ Γ) (e : Owns P w (σ.subst (Env.read ρ)) δ φ) :
    Holds P w σ (⟨δ,ρ,φ⟩ :: Γ) := by
  intro t l
  rcases List.mem_cons.mp l with rfl|l
  · exact e
  exact m _ l

theorem Short.add (m : Short D Γ) (e : φ.shape.depth ≤ D) :
    Short D (⟨δ,ρ,φ⟩ :: Γ) := by
  intro t l
  rcases List.mem_cons.mp l with rfl|l
  · exact e
  exact m _ l

theorem Short.mono (m : Short D Γ) (e : D ≤ n) : Short n Γ :=
  fun _ l => (m _ l).trans e

#print axioms Holds.close

end

end Value

end Run

end OneY.WeakTR
