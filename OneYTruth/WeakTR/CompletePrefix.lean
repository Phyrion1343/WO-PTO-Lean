import OneYTruth.WeakTR.Service

/-! The invariant below a request number. Unused request numbers have no logical force. -/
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

variable {e : Entry} {U : Service P D n} {r₀ : Book.Request}

def eligible (D : ℕ) : Book.Request → Prop
  | .pick _ S i p => S ≠ .ord ∧ Low p ∧ (pickForm S i p).shape.depth ≤ D
  | .seal _ p | .sectionAt _ p _ => Body p ∧ (row p).shape.depth ≤ D

def satisfied (U : Service P D n) (w : World) (a : ℕ) (σ : Store) : Book.Request → Prop
  | .pick ρ S i φ => retains P w σ (seatPick ρ S i φ) (pickForm S i φ)
  | .seal ρ φ => U.valid w a (σ.subst (Env.read ρ)) φ (σ.ord (key ρ φ))
  | .sectionAt ρ φ i => retains P w σ (seat ρ φ i) (row φ)

theorem satisfied.fixed (h : satisfied U w a σ r₀) (p : Prev j σ τ) (l : name r₀ < j) :
    satisfied U w a τ r₀ := by
  cases r₀ with
  | pick ρ S i φ => exact p.retains ((oldPick ρ S i φ).mono l) h
  | sectionAt ρ φ i => exact p.retains ((oldSeat ρ φ i).mono l) h
  | «seal» ρ φ =>
    rw [satisfied,← p.fixed ((key_old _ _).mono l.le),← (p (key ρ φ) l).2.2]
    exact h

theorem satisfied.travel (h : satisfied U w a σ r₀) (p : eligible D r₀)
    (u : Safe w a σ) (t : Travel w a D v f) :
    satisfied U v (f a) (lift f σ) r₀ := by
  cases r₀ with
  | pick ρ S i φ =>
    exact Owns.travel (φ:=pickForm S i φ) (δ:=true) h (u.sub _) p.2.2 t
  | sectionAt ρ φ i =>
    exact Owns.travel (φ:=row φ) (δ:=true) h (u.sub _) p.2 t
  | «seal» ρ φ => exact U.relocate h t

structure RecordAt (U : Service P D n) (w : World) (a x : ℕ) (σ : Store) (j : ℕ) : Prop where
  place : Posture w a x
  store : Present w x σ
  init : Initial w σ
  built : ∀ r, eligible D r → name r < j → satisfied U w a σ r

namespace RecordAt
variable (h : RecordAt U w a x σ j)
include h

theorem high : Safe w a σ := h.store.2.higher h.place.start.earlier h.place.start.available

theorem travel (t : Travel w a D v f) : RecordAt U v (f a) (f x) (lift f σ) j :=
  ⟨h.place.move t,h.store.travel h.place t,h.init.travel t,
    fun r d l => (h.built r d l).travel d h.high t⟩

theorem add (l : Lane w a x D e y) (_p : eligible D r₀) (k : name r₀ = j)
    (u : Prev j σ τ) (q : Present w y τ) (s : satisfied U w a τ r₀) :
    RecordAt U w a y τ (j+1) := by
  have v := Nat.lt_of_le_of_lt (Nat.zero_le _) (Source.Book.after r₀)
  refine ⟨l.late,q,u.initial (v.trans_eq k) h.init,?_⟩
  intro r d i
  obtain t|t := (Nat.le_of_lt_succ i).lt_or_eq
  · exact (h.built _ d t).fixed u t
  obtain rfl := distinct (t.trans k.symm)
  exact s

theorem skip (l : Lane w a x D e y) (q : ¬∃ r, eligible D r ∧ name r = j) :
    RecordAt U w a y σ (j+1) := by
  refine ⟨l.late,h.store.up l,h.init,?_⟩
  intro r d i
  exact h.built r d (lt_of_le_of_ne (Nat.le_of_lt_succ i) fun e => q ⟨_,d,e⟩)

theorem done (p : Register Γ) (b : Short D Γ) (l : ∀ t ∈ Γ, Older t.env j) :
    Holds P w σ Γ := by
  rintro ⟨δ,ρ,φ⟩ e
  obtain ⟨d,g⟩ := p _ e
  change δ = true at d
  subst δ
  have t : φ.shape.depth ≤ D := b _ e
  have z : Older ρ j := l _ e
  change Special ρ φ at g
  rcases g with ⟨τ,S,i,u,a,r,rfl,rfl⟩|⟨τ,i,u,a,rfl,rfl⟩
  · have y := z S i
    rw [pick_eq] at y
    exact h.built (.pick τ S i u) ⟨a,r,t⟩ y
  have y := z .ord 0
  rw [seat_eq] at y
  exact h.built (.sectionAt τ u i) ⟨a,t⟩ y

end RecordAt

#print axioms RecordAt.done

end

end Value

end Run

end OneY.WeakTR
