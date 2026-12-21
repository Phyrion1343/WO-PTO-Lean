import OneYTruth.WeakTR.Vault

/-! An active ticket and the separate height condition required on a child. -/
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

def Gate (P : Presentation) (k : ℕ) (E : Diagram) (i : ℕ) (w : World) (a b : ℕ) :=
  E.ok a ∧ 13 < ht w.word a ∧ ∃ x y z, Ticket w.word a x y z b ∧
    Filed w z (archive P (ledger P k) E a i)

structure Child (P : Presentation) (k : ℕ) (E : Diagram) (i : ℕ)
    (w : World) (c a b : ℕ) : Prop where
  active : Gate P k E i w c b
  reach : full w.word c a
  height : ht w.word c+k ≤ ht w.word a

namespace Gate
variable (h : Gate P k E i w a b)
include h

theorem reach : full w.word a b := by
  obtain ⟨_,_,_,_,_,t,_⟩ := h
  exact t.reach

theorem topOne : top w.word a = 1 := by
  obtain ⟨_,_,_,_,_,t,_⟩ := h
  exact t.head

theorem move (r : Image w b v f) : Gate P k (E.map f) i v (f a) (f b) := by
  obtain ⟨e,l,x,y,z,t,d⟩ := h
  have j := d.move (r.short t.sleep.early.le)
  rw [rebase_archive] at j
  exact ⟨e.shift r.map.mono,l.trans_le (r.map.taller (Nat.lt_succ_of_le t.reach.lt.le)),
    _,_,_,r.map.ticket t (Nat.lt_succ_self _),j⟩

theorem run (r : Future w b v f) : Gate P k (E.map f) i v (f a) v.stop :=
  r.endAt ▸ h.move r.toImage

theorem advance (r : anc w.word j b c) (d : ht w.word a ≤ j) : Gate P k E i w a c := by
  obtain ⟨e,l,x,y,z,t,m⟩ := h
  exact ⟨e,l,x,y,z,t.advance r d,m⟩

end Gate

theorem Gate.cross (h : Gate P k E i w a w.stop)
    (d : Landing w r v b) (l : ht w.word a < r) : Gate P k E i v a b := by
  obtain ⟨e,s,x,y,z,t,m⟩ := h
  refine ⟨e,s.trans_eq (d.same.height t.reach.lt),x,y,z,d.ticket t l,?_⟩
  exact m.move (d.image t.sleep.early)

theorem Gate.pass (h : Gate P k E i w a w.stop) (d : Pass w p v f)
    (l : ht w.word a < p.cost w.word) : Gate P k (E.map f) i v (f a) v.stop := by
  obtain ⟨_,_,r,m⟩ := d
  exact (h.cross r l).run m

theorem Child.run (h : Child P k E i w c a b) (d : Future w b v f)
    (l : a < b) : Child P k (E.map f) i v (f c) (f a) v.stop :=
  ⟨h.active.run d,d.map.allRows h.reach (Nat.lt_succ_of_le l.le),
    d.map.room h.reach h.height (Nat.lt_succ_of_le l.le)⟩

theorem returnToken (h : ((token P k E a).get i).Has w)
    (r : full w.word a b) (l : b < w.stop)
    (body : ∀ v, Future w b v id → ∀ c, Child P k E i v c a v.stop → Win P v) : Win P w := by
  obtain ⟨_,c,x,y,z,e,j,d⟩ := token_iff.mp h
  obtain ⟨v,t,o,f,m⟩ := d.collect r l
  apply Win.back _ t o
  have b₀ := Nat.lt_succ_of_le (d.ready.1.reach.lt.trans r.lt).le
  exact body v f c ⟨⟨e,j.trans_le (f.map.taller b₀),x,y,z,m.ready.1,m.record⟩,
    f.map.allRows d.ready.1.reach (Nat.lt_succ_of_le r.lt.le),
    f.map.room d.ready.1.reach d.ready.2 (Nat.lt_succ_of_le r.lt.le)⟩

#print axioms Gate.pass
#print axioms returnToken

end

end Value

end Run

end OneY.WeakTR
