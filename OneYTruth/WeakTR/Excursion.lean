import OneYTruth.WeakTR.FirstRequest
import OneYTruth.WeakTR.CompleteBook

/-! Transport on a finite segment of ordinary proof steps. -/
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

open Source.Book

def Diagram.read (σ : Store) : Diagram := ⟨σ.real 1,σ.real 2⟩

theorem read_lift (σ : Store) (f) : Diagram.read (lift f σ) = (Diagram.read σ).map f := rfl

theorem read_ok (h : ready b σ) : (Diagram.read σ).ok b := ⟨h.1 _,h.1 _⟩

theorem RealName.ok.shift (d : X.ok b) (h : StrictMono f) : (X.map f).ok (f b) :=
  RealName.sort.shift d h

theorem RealName.ok.later (d : X.ok b) (h : b ≤ y) : X.ok y :=
  RealName.sort.later d h

theorem RealName.ok.step (d : X.ok w.stop) (h : Shift w a D v f) : (X.map f).ok v.stop :=
  (d.shift h.mono).later h.higher

theorem RealName.ok.travel (d : X.ok w.stop) (h : Travel w a D v f) : (X.map f).ok v.stop :=
  (d.shift h.mono).later h.higher

theorem Diagram.ok.step (d : E.ok w.stop) (h : Shift w a D v f) : (E.map f).ok v.stop :=
  (d.shift h.mono).later h.higher

theorem Diagram.ok.travel (d : E.ok w.stop) (h : Travel w a D v f) : (E.map f).ok v.stop :=
  (d.shift h.mono).later h.higher

def Above (w : World) (a D r : ℕ) := r < (Charge a D).cost w.word

theorem Above.low (h : Above w a D r) (l : n ≤ r) : Above w a D n := l.trans_lt h

theorem Above.step (h : Above w a D r) (l : a < w.stop) (e : Shift w a D v f) :
    Above v (f a) D r := by
  have t := (e.image l).map.taller (Nat.lt_succ_self _)
  simp only [Above,Charge,offset_cost] at h ⊢
  exact h.trans_le (Nat.add_le_add_right t _)

theorem Travel.has (m : Travel w a D v f) (h : A.Has w)
    (l : a < w.stop) (e : Above w a D r)
    (small : ∀ (s : ZeroY.Expr) g, (A.map g).fee.cost s ≤ r) : (A.map f).Has v := by
  induction m generalizing A with
  | @one w v a D f t =>
    apply t.has h
    have := small w.word id
    rw [Value.ident] at this
    exact this.trans_lt e
  | @comp w v u a D f g t j ih jh =>
    rw [← Value.comp]
    have t₀ := (t.image l).map.taller (Nat.lt_succ_self _)
    have e₀ : Above v (f a) D r := by
      simp only [Above,Charge,offset_cost] at e ⊢
      exact e.trans_le (Nat.add_le_add_right t₀ _)
    apply jh (ih h l e small) ((t.mono l).trans_le t.higher) e₀
    intro s k
    rw [Value.comp]; exact small _ _

theorem Has.get_travel (d : (X.get i).Has w) (t : Travel w a D v f)
    (l : a < w.stop) (e : Above w a D 2) : ((X.map f).get i).Has v :=
  t.has d l e (by intro s g; rw [show (X.get i).map g = (X.map g).get i from rfl,
    (X.map g).small];exact le_rfl)

theorem Has.miss_travel (d : (recv P (X.get i)).Has w) (t : Travel w a D v f)
    (l : a < w.stop) (e : Above w a D 3) : (recv P ((X.map f).get i)).Has v := by
  have q := t.has d l e (by
    intro s g
    rw [recv_move,recv_fee,show (X.get i).map g = (X.map g).get i from rfl,(X.map g).small]
    exact le_rfl)
  rw [recv_move] at q; exact q

theorem Has.progress_travel (d : (progressive P E X).Has w) (t : Travel w a D v f)
    (l : a < w.stop) (e : Above w a D 9) :
    (progressive P (E.map f) (X.map f)).Has v := by
  have q := t.has d l e (by intro s g; rw [progressive_map];exact le_rfl)
  rw [progressive_map] at q; exact q

theorem Safe.low (d : Safe w a σ) (h : 6 ≤ D) : Above w a D 13 := by
  have := d.2.1
  simp only [Above,Charge,offset_cost]; omega

#print axioms Travel.has

end

end Value

end Run

end OneY.WeakTR
