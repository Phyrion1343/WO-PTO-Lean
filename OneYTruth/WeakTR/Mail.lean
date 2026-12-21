import OneYTruth.WeakTR.Induction

/-! A low membership atom stores the actual value at the indicated column. Invoking that value requires a separate paid link. -/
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

def mail (m : ℕ) (A : Value) : Value where
  fee := .lit 2
  give f w b := f m < b ∧ (A.map f).Here w (f m)
  move := by
    intro f w b v g e d
    rw [← Value.comp]
    exact ⟨d.map.mono e.1,e.2.move (d.short e.1.le)⟩
  across := by
    intro f w v b k e d _
    have z := e.2.move (d.image e.1)
    rw [Value.ident] at z
    exact ⟨d.below e.1,z⟩

theorem mail_map (m : ℕ) (A : Value) (f) :
    (mail m A).map f = mail (f m) (A.map f) := by
  apply Value.eq rfl
  intro g w b
  simp only [mail,Value.map,Value.Here]

theorem mail_has (m : ℕ) (A : Value) :
    (mail m A).Has w ↔ m < w.stop ∧ A.Here w m := by
  change (m < w.stop ∧ (A.map id).Here w m) ↔ _
  rw [Value.ident]

structure Lock (w : World) (a D k m : ℕ) : Prop where
  low : k < D
  tip : top w.word m = 1
  paid : (Charge a k).Owes w.word m w.stop

variable {m : ℕ}

theorem charge_inc (w : World) (a : ℕ) (l : k < D) :
    (Charge a k).cost w.word < (Charge a D).cost w.word := by
  simp only [Charge,offset_cost]; omega

namespace Lock
variable (h : Lock w a D k m)
include h

theorem earlier : m < w.stop := h.paid.lt

theorem move (l : Shift w a D v f) : Lock v (f a) D k (f m) := by
  have e := h.earlier
  refine ⟨h.low,((l.image e).map.tip (Nat.lt_succ_self _)).trans h.tip,?_⟩
  have b := charge_inc w a h.low
  rcases l with ⟨u,x,t,g⟩|⟨rfl,t⟩
  · simpa only [Charge,offset_map] using g.link (t.owe h.paid b)
  exact t.owe h.paid b

theorem travel (l : Travel w a D v f) : Lock v (f a) D k (f m) := by
  induction l generalizing m with
  | one t => exact h.move t
  | comp _ _ i j => exact j (i h)

theorem extract (e : (mail m A).Has w) (b : A.Bound m)
    (u : (recv P A).Has w) (l : (recv P A).fee.cost w.word < (Charge a k).cost w.word) :
    Win P w := by
  obtain ⟨v,z,n,d⟩ := call h.paid h.tip (show 0 < (Charge a k).cost w.word from
    Nat.lt_of_le_of_lt (Nat.zero_le _) l)
  have t := ((mail_has _ _).mp e).2.run z
  rw [b (redirect m v.stop) id (fun _ i => redirect_before i),Value.ident] at t
  exact (Has.send (u.cross (Landing.door h.tip d (le_of_eq n.symm)) l) t).back d.step n

end Lock

#print axioms Lock.extract

end

end Value

end Run

end OneY.WeakTR
