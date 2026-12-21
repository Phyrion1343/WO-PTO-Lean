import OneYTruth.WeakTR.Choose

/-! Ordering actual pairs of spare entries by the heights of full ancestors. -/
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

variable {e r₀ : Entry} {L : List Entry}

theorem z_le (h : Panel s e) : e.z < e.T := h.link.lt.trans h.main.lt
theorem end_le (h : Panel s e) : e.T < e.d := h.gap.trans (Nat.lt_add_of_pos_right (by decide))

theorem by_index (k : Ready s L f N) (i j : ℕ) (l : i < j)
    (q : j < L.length) : L[i].d < L[j].z :=
  List.pairwise_iff_getElem.mp k.order _ _ (l.trans q) q l

theorem tower (k : Ready s L f N) (i j : ℕ) (l : i < j)
    (q : j < L.length) : full s L[i].T L[j].T := by
  have e := k.available _ (List.getElem_mem (n:=i) (l.trans q)) 0 (Nat.zero_le _)
  have t := k.available _ (List.getElem_mem (n:=j) q) 0 (Nat.zero_le _)
  exact heads e.reach t.reach
    ((end_le e.toPanel).trans ((by_index k i j l q).trans (z_le t.toPanel)))

theorem spaced (k : Ready s L f N) (i d : ℕ) (q : i+d < L.length) :
    ht s L[i].T + d ≤ ht s L[i+d].T := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have l : i+d < i+d.succ := Nat.lt_succ_self _
    exact (Nat.succ_le_succ (ih (l.trans q))).trans (full_lt (tower k _ _ l q))

structure Posture (w : World) (a x : ℕ) : Prop where
  start : Stopper w a x
  base : 2 ≤ ht w.word x

structure Lane (w : World) (a x D : ℕ) (e : Entry) (y : ℕ) : Prop where
  old : Posture w a x
  active : Usable w.word e a
  early : x < e.z
  room : ht w.word x + 2*D < ht w.word e.T
  bound : full w.word e.T y
  after : e.d < y
  gap : ht w.word e.T + 2*D + 16 < ht w.word y
  late : Posture w a y

def Lanes (w : World) (a x D : ℕ) : ℕ → Prop
  | 0 => Posture w a x
  | n+1 => ∃ e y, Lane w a x D e y ∧ Lanes w a y D n

theorem Posture.move (h : Posture w a x) (d : Travel w a D v f) : Posture v (f a) (f x) :=
  ⟨h.start.travel d,h.base.trans ((d.image h.start.access.lt).map.taller (Nat.lt_succ_self _))⟩

theorem Lane.move (h : Lane w a x D e y) (d : Travel w a D v f) :
    Lane v (f a) (f x) D (e.map f) (f y) := by
  have c := (d.image h.old.start.available.lt).map
  have g := Nat.lt_succ_self a
  have t := h.active.reach.lt.trans g
  have b := h.late.start.earlier.lt.trans g
  have z := heads h.old.start.earlier h.active.reach (h.early.trans (z_le h.active.toPanel))
  refine ⟨h.old.move d,c.entry h.active g,d.mono h.early,?_,c.allRows h.bound b,
    ((c.plate h.active g).2.2.1).trans_lt (d.mono h.after),?_,h.late.move d⟩
  · have e := c.room (i:=2*D+1) z (by rw [← Nat.add_assoc]; exact h.room) t
    rw [← Nat.add_assoc] at e
    exact e
  have u := c.room (i:=2*D+16+1) h.bound (by simp only [← Nat.add_assoc]; exact h.gap) b
  simp only [← Nat.add_assoc] at u; exact u

theorem Lanes.move (h : Lanes w a x D n) (d : Travel w a D v f) :
    Lanes v (f a) (f x) D n := by
  induction n generalizing x with
  | zero => exact Posture.move h d
  | succ n ih =>
    obtain ⟨e,y,l,r⟩ := h
    exact ⟨_,_,l.move d,ih r⟩

#print axioms Lanes.move

end

end Value

end Run

end OneY.WeakTR
