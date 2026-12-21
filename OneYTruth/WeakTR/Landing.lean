import OneYTruth.WeakTR.World

/-! Transport across a newly paid seam only for demands below the row actually paid. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

/-- Old data are carried in their entirety. Expensive old links to
the active position are deliberately excluded. -/
structure Landing (w : World) (k : ℕ) (v : World) (b : ℕ) : Prop where
  step : v.rank < w.rank
  news : w.known ⊆ v.known
  same : Fixes w.word v.word w.stop
  later : w.stop ≤ b
  pivot : ∃ a, top w.word a = 1 ∧ anc w.word k a w.stop ∧ ∀ j, j < k → anc v.word j a b
  into : ∀ {x i}, anc w.word i x w.stop → i < k → anc v.word i x b

theorem Image.fixed (m : v.rank ≤ w.rank) (h : w.known ⊆ v.known)
    (d : Fixes w.word v.word n) (l : x < n) : Image w x v id :=
  ⟨m,h,(carry_fixed d).shorten l⟩

namespace Landing

theorem door (e : top w.word a = 1) (h : Door w.word v.word a k) (d : w.known ⊆ v.known) :
    Landing w k v v.stop :=
  ⟨History.descent_lt h.step,d,h.same,h.endAt.ge,⟨a,e,h.pay,fun _ l => h.link (down h.pay l.le) l⟩,h.link⟩

theorem atBatch (e : top w.word a = 1) (h : Batch w.word v.word a k N f) (d : w.known ⊆ v.known)
    (p : 0 < i) (r : i ≤ N) : Landing w k v (f i) :=
  ⟨History.descent_lt h.step,d,h.stays,h.prior p,⟨a,e,h.paid,
    fun _ l => h.arrived (down h.paid l.le) l p r⟩,fun a t => h.arrived a t p r⟩

variable (h : Landing w k v b)
include h

theorem below (l : x < w.stop) : x < b := l.trans_le h.later

theorem image (l : x < w.stop) : Image w x v id :=
  .fixed h.step.le h.news h.same l

theorem owe (d : p.Owes w.word x w.stop) (m : p.cost w.word < k) :
    p.Owes v.word x b := by
  refine ⟨d.1.lift h.same d.lt,?_⟩
  rw [← d.1.agree h.same d.lt.le]
  exact h.into d.2 m

theorem fullEdge (d : full w.word x w.stop) (m : ht w.word x < k) :
    full v.word x b := by
  unfold full
  rw [← show ht w.word x = ht v.word x from h.same.height d.lt]
  exact h.into d m

theorem price (d : p.At w.word w.stop) (m : p.cost w.word < k) :
    p.At v.word b :=
  Price.modify (s:=w.word) d (fun _ t r => h.fullEdge t (r.trans_lt m))

theorem ticket (d : Ticket w.word a x y z w.stop) (m : ht w.word a < k) :
    Ticket v.word a x y z b := by
  obtain ⟨c,hc,p,t⟩ := h.pivot
  have C := d.before p m hc
  have z := (carry_fixed h.same).ticket C p.lt
  exact z.advance (t _ m) (h.same.height (C.reach.lt.trans p.lt)).ge

theorem entry {e : Entry} (d : Usable w.word e w.stop) (m : ht w.word e.T < k) :
    Usable v.word e b := by
  have j := h.ticket d.ticket m
  exact ⟨d.toPanel.keep h.same d.later,j.reach,j.sleep.external,j.sleep.missed,j.sleep.early⟩

end Landing

#print axioms Landing.owe

end Run

end OneY.WeakTR
