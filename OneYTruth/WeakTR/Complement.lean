import OneYTruth.WeakTR.Counter

/-! The real of failed stages is a stored continuation for each bit. Both directions use a paid mailbox. -/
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

def complement (P : Presentation) (m : ℕ) (X : RealName) : RealName where
  get i := mail m (recv P (X.get i))
  small _ := rfl

theorem complement_map (P : Presentation) (m : ℕ) (X : RealName) (f) :
    (complement P m X).map f = complement P (f m) (X.map f) := by
  apply RealName.eq
  intro i
  simp only [RealName.map,complement,mail_map,recv_move]

theorem complement_ok (P : Presentation) (e : X.ok m) (l : m < a) :
    (complement P m X).ok a := by
  intro i
  constructor
  · intro f g h
    change ((complement P m X).map f).get i = ((complement P m X).map g).get i
    rw [complement_map,complement_map,h m l,show X.map f = X.map g from
      RealName.sort.support e (h.short l.le)]
  intro g t w x _ d v f y u b _ r
  simp only [complement,mail_map,Here,mail,Value.ident,id_eq] at d ⊢
  change f (g m) < y ∧ ((recv P (X.get i)).map (f ∘ g)).Here v (f (g m))
  rw [← Value.comp]
  exact ⟨(u (t l)).trans_le b,Here.move (A := (recv P (X.get i)).map g) d.2 (r _ (t l))⟩

theorem Lock.putMiss (z : Lock w a D 2 m) (c : Fuel a D 1 w) (e : X.ok m)
    (t : (recv P (X.get i)).Has w)
    (d : (recv P ((complement P m X).get i)).Has w) : Win P w := by
  apply z.post c ((e i).1.recv P) _ _ t d
  · rw [recv_fee,X.small]; trivial
  rw [recv_fee,X.small,Price.cost,Charge,offset_cost]
  change 2 + 1 < _; omega

theorem Lock.getMiss (z : Lock w a D 2 m) (c : Fuel a D (n+1) w) (e : X.ok m)
    (d : ((complement P m X).get i).Has w)
    (body : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      (recv P ((X.map f).get i)).Has v → Win P v) : Win P w := by
  have s := ((e i).1.later z.earlier.le).recv P
  have h : 4 < (Charge a D).cost w.word := by
    have := z.low; rw [Charge,offset_cost]; omega
  apply takeArg c ⟨s.recv P,by rw [recv_fee,recv_fee,X.small]; trivial,
    by rw [recv_fee,recv_fee,X.small]; exact h⟩ _ s
  · intro v g _ y
    have u : Shift w a D v id := .inr ⟨rfl,g⟩
    have d₀ : ((complement P m X).get i).Has v :=
      d.cross g (show 2 < _ from (show 2 < 4 by decide).trans h)
    apply (z.move u).extract d₀ ((e i).1.recv P) y
    rw [recv_fee,recv_fee,X.small,Charge,offset_cost]
    change 4 < ht v.word _ + _; omega
  intro v f g l y
  rw [recv_move] at y
  exact body v f (.inl g) (pay_map l) y

#print axioms Lock.getMiss
#print axioms Lock.putMiss

end

end Value

end Run

end OneY.WeakTR
