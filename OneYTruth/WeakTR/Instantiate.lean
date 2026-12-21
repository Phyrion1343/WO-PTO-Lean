import OneYTruth.WeakTR.AtomicWorld

/-! Ground instantiation and generalization at a fixed Henkin name. -/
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

theorem lift_sub (σ : Store) (f : ℕ → ℕ) (ρ : Names) :
    lift f (σ.subst ρ) = (lift f σ).subst ρ := rfl

theorem sub_num (σ : Store) (ρ : Env) (x y : ℕ) :
    σ.subst (Env.read (Env.put ρ .num x y)) =
      putN (σ.subst (Env.read ρ)) x (σ.num y) := by
  rw [Env.read_put]; simp [Val.write,Val.subst,putN,comp_update]

theorem sub_real (σ : Store) (ρ : Env) (x y : ℕ) :
    σ.subst (Env.read (Env.put ρ .set x y)) =
      putR (σ.subst (Env.read ρ)) x (σ.real y) := by
  rw [Env.read_put]; simp [Val.write,Val.subst,putR,comp_update]

theorem Owns.inst (h : Owns P w (σ.subst (Env.read ρ)) true (.all S x φ))
    (s : S ≠ .ord) (o : ready w.stop σ)
    (l : Owns P w (σ.subst (Env.read (Env.put ρ S x y))) false φ) : Win P w := by
  cases S with
  | ord => contradiction
  | num => rw [sub_num] at l; exact h.num _ l
  | set => rw [sub_real] at l; exact h.real (o.1 y) l

theorem put_num (P : Presentation) (i x : ℕ) (σ : Store) (φ : Source.Form) :
    denote P (putN σ i x) (.all .num i φ) = denote P σ (.all .num i φ) := by
  apply congrArg (universal P)
  apply familyEq
  · exact (label P φ).grade (putN σ i x) σ rfl
  intro f y
  simp only [famN,liftN]
  simp [putN]

theorem put_real (P : Presentation) (i : ℕ) (X : RealName) (σ : Store) (φ : Source.Form) :
    denote P (putR σ i X) (.all .set i φ) = denote P σ (.all .set i φ) := by
  apply congrArg (universal P)
  apply familyEq
  · exact (label P φ).grade (putR σ i X) σ rfl
  intro f y
  simp only [famR,liftR]
  simp [putR]

theorem Owns.atPick (h : Owns P w (σ.subst (Env.read ρ)) δ (.all S x φ))
    (s : S ≠ .ord) :
    Owns P w (σ.subst (Env.read (seatPick ρ S x φ))) δ (.all S x φ) := by
  unfold seatPick Owns
  cases S with
  | ord => contradiction
  | num => rw [sub_num,put_num]; exact h
  | set => rw [sub_real,put_real]; exact h

theorem Safe.parts (h : Safe w a σ) (l : ready w.stop τ) (e : τ.ord = σ.ord) :
    Safe w a τ := ⟨l,h.2.1,h.2.2.1,by rw [e]; exact h.2.2.2⟩

theorem Safe.num (h : Safe w a σ) (x y : ℕ) : Safe w a (putN σ x y) :=
  h.parts h.1 rfl

theorem Safe.real (h : Safe w a σ) (x : ℕ) {X : RealName} (d : X.ok w.stop) :
    Safe w a (putR σ x X) := by
  refine h.parts ⟨?_,h.1.2⟩ rfl
  intro i
  simp only [putR,update_apply]
  split
  · exact d
  exact h.1.1 _

#print axioms Owns.inst
#print axioms Owns.atPick

end

end Value

end Run

end OneY.WeakTR
