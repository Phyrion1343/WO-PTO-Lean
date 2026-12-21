import OneYTruth.WeakTR.Lanes

/-! A common finite layout is chosen before the universal challenge. Its length depends on proof depth and the number of requests. -/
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

variable {L : List Entry}

def width (D : ℕ) := (2*D+1)+(2*D+17)

theorem positions (r : Ready w.word L f N) (e : 0 < N)
    (i : ℕ) (l : i < L.length) : Posture w (f 0) L[i].T := by
  have z := r.available _ (List.getElem_mem l) 0 (Nat.zero_le _)
  have h : full w.word (f 0) w.stop := by
    rw [show w.stop = _ from r.lastEq]; exact r.access _ _ e le_rfl
  exact ⟨⟨z.reach,z.topT,h⟩,(by have := z.high.trans (full_lt z.main); omega)⟩

theorem prepareLanes (r : Ready w.word L f N) (e : 0 < N) (i n : ℕ)
    (l : i + n * width D < L.length) : Lanes w (f 0) L[i].T D n := by
  induction n generalizing i with
  | zero => exact positions r e _ (by simpa using l)
  | succ n ih =>
    let j := i+(2*D+1)
    let k := j+(2*D+17)
    have a : k + n*width D < L.length := by
      rw [Nat.succ_mul] at l
      unfold k j; unfold width at *; omega
    have d : k < L.length := by omega
    have b : j < k := Nat.lt_add_of_pos_right (by omega)
    have u : i < j := Nat.lt_add_of_pos_right (by omega)
    have t := r.available _ (List.getElem_mem (n:=j) (b.trans d)) 0 (Nat.zero_le _)
    have g := r.available _ (List.getElem_mem (n:=i) (u.trans (b.trans d))) 0 (Nat.zero_le _)
    have v := r.available _ (List.getElem_mem (n:=k) d) 0 (Nat.zero_le _)
    refine ⟨L[j],L[k].T,⟨positions r e i _,t,
      (end_le g.toPanel).trans (by_index r i j u (b.trans d)),?_,tower r j k b d,
      (by_index r j k b d).trans (z_le v.toPanel),?_,positions r e k d⟩,ih k a⟩
    · have q := spaced r i (2*D+1) (b.trans d)
      rw [← Nat.add_assoc] at q
      exact q
    have q := spaced r j (2*D+17) d
    rw [← Nat.add_assoc] at q
    exact q

theorem entrance (r : Ready w.word L f N) (e : 2*D+3 < N)
    (l : L.length = n*width D+1) :
    ∃ a x, Lanes w a x D n ∧ ∀ j, Fuel a D j w := by
  refine ⟨f 0,_,prepareLanes r (by omega) 0 n (by omega),funded r e⟩

variable {e : Entry}

theorem Lane.first (h : Lane w a x D e y) : full w.word x e.T :=
  heads h.old.start.earlier h.active.reach (h.early.trans (z_le h.active.toPanel))

theorem Lane.sides (h : Lane w a x D e y) : full w.word x y := extend h.first h.bound

theorem Lane.span (h : Lane w a x D e y) (p : ready x σ) (s : Safe w x σ) :
    Span w a e.T x D σ :=
  ⟨⟨h.active.reach,h.active.topT,h.old.start.available⟩,h.first,h.room,p.later h.first.lt.le,s⟩

theorem Lanes.base (h : Lanes w a x D n) : Posture w a x := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨_,_,t,_⟩ := h
    exact t.old

#print axioms entrance

end

end Value

end Run

end OneY.WeakTR
