import OneYTruth.WeakTR.Value

/-! A call of a function receives both its argument and the receiving continuation. -/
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

def recv (P : Presentation) (A : Value) : Value :=
  program A.fee.up (fun f w => (A.map f).Has w → Win P w)

def arr (P : Presentation) (A B : Value) : Value :=
  program (A.fee.join B.fee.up).up (fun f w =>
    (A.map f).Has w → (recv P (B.map f)).Has w → Win P w)

@[simp] theorem recv_fee (P : Presentation) (A : Value) : (recv P A).fee = A.fee.up := rfl
@[simp] theorem arr_fee (P : Presentation) (A B : Value) :
    (arr P A B).fee = (A.fee.join B.fee.up).up := rfl

theorem recv_move (P : Presentation) (A : Value) (f : ℕ → ℕ) :
    (recv P A).map f = recv P (A.map f) := by
  unfold recv
  rw [program_map]
  refine congrArg (program _) ?_
  funext g w
  dsimp only [Test.rebase]
  rw [comp]

theorem arr_move (P : Presentation) (A B : Value) (f : ℕ → ℕ) :
    (arr P A B).map f = arr P (A.map f) (B.map f) := by
  unfold arr
  rw [program_map]
  refine congrArg (program _) ?_
  funext g w
  dsimp only [Test.rebase]
  rw [comp,comp]

theorem Bound.recv (h : A.Bound a) (P : Presentation) : (A.recv P).Bound a := by
  intro f g e
  rw [recv_move,recv_move,h f g e]

theorem Bound.arr (h : A.Bound a) (m : B.Bound a) (P : Presentation) :
    (arr P A B).Bound a := by
  intro f g e
  rw [arr_move,arr_move,h f g e,m f g e]

theorem Has.send (h : (recv P A).Has w) (m : A.Has w) : Win P w := by
  obtain ⟨v,a,t,k,r⟩ := invoke h (Nat.succ_pos _)
  apply Win.back _ a t
  rw [ident] at r
  exact r (m.cross k (Nat.lt_succ_self _))

theorem Has.apply (h : (arr P A B).Has w) (m : A.Has w) (l : (recv P B).Has w) : Win P w := by
  obtain ⟨v,a,t,k,r⟩ := invoke h (Nat.succ_pos _)
  apply Win.back _ a t
  rw [ident,ident] at r
  exact r (m.cross k (Nat.lt_succ_of_le (le_max_left _ _)))
    (l.cross k (Nat.lt_succ_of_le (le_max_right _ _)))

def Fits (w : World) (p : Price) (A : Value) :=
  A.Bound w.stop ∧ A.fee.At w.word w.stop ∧ A.fee.cost w.word < p.cost w.word

def Pass (w : World) (p : Price) (v : World) (f : ℕ → ℕ) : Prop :=
  ∃ u x, Landing w (p.cost w.word) u x ∧ Future u x v f

theorem Has.pass (h : A.Has w) (j : Pass w p v f) (l : A.fee.cost w.word < p.cost w.word) :
    (A.map f).Has v := by
  obtain ⟨_,_,m,k⟩ := j
  exact (h.cross m l).run k

theorem bind {K : Test} (c : Reserve w p (n+1) w.stop) (a : Reads w.stop K)
    (b : q.At w.word w.stop) (l : q.cost w.word < p.cost w.word)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop → K f v)
    (rest : ∀ v, Landing w (p.cost w.word) v v.stop → Reserve v p n v.stop →
      (program q K).Has v → Win P v) : Win P w :=
  Program.alloc c a b l (fun _ _ d _ _ e => body _ _ ⟨_,_,d,e⟩)
    (fun _ d r h => rest _ d r ((program_here _ _).mpr h))

#print axioms Has.send
#print axioms Has.apply

end Value

end Run

end OneY.WeakTR
