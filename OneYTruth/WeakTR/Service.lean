import OneYTruth.WeakTR.Register

/-! The remaining interface for one independent recursion. A published key can be used at all of its later named stages. -/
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

variable {e : Entry} {Z H₀ : ClassName}

def stage (σ : Store) (i : ℕ) (E H : ClassName) :=
  putC (putC (putN σ 0 i) 1 E) 0 H

theorem stage_seat (σ : Store) (ρ : Env) (φ : Source.Form) (i : ℕ) :
    σ.subst (Env.read (seat ρ φ i)) = stage (σ.subst (Env.read ρ)) (σ.num i)
      (σ.ord (key ρ φ)) (σ.ord (name (.sectionAt ρ φ i))) := by
  simp only [read_seat,Val.subst,stage,putC,putN,comp_update]

theorem section_install
    (u : Owns P w (stage (σ.subst (Env.read ρ)) (σ.num i) (σ.ord (key ρ φ)) H₀)
      true (row φ)) :
    retains P w (putC σ (name (.sectionAt ρ φ i)) H₀) (seat ρ φ i) (row φ) := by
  have l := (prior ρ φ i).1
  unfold retains
  rw [stage_seat,← (Prev.ord _ _ _).fixed ((key_old ρ φ).mono l.le)]
  simp only [putC,update_self,update_of_ne l.ne]; exact u

def Licensed (w : World) (x : ℕ) (Z : ClassName) :=
  Z.ok x ∧ Under w.word x Z.fee

/-- The public key only uses the store in its own lower vocabulary.
A single declaration must handle every future numerical argument. -/
structure Service (P : Presentation) (D n : ℕ) where
  valid : World → ℕ → Store → Source.Form → ClassName → Prop
  relocate : ∀ {w a σ φ Z v f}, valid w a σ φ Z → Travel w a D v f →
    valid v (f a) (lift f σ) φ (Z.map f)
  publish : ∀ {w a σ φ x y e}, Lane w a x D e y → ready x σ → Safe w x σ →
    Body φ → (row φ).shape.depth ≤ D →
    ∃ Z, Licensed w y Z ∧ valid w a σ φ Z
  read : ∀ {w a σ φ Z x y e}, Lane w a x D e y → ready x σ → Safe w x σ →
    Body φ → (row φ).shape.depth ≤ D → valid w a σ φ Z → Licensed w x Z →
    ∀ i k, Fuel a D (k+n) w →
      (∀ v f, Travel w a D v f → Fuel (f a) D k v →
        ∀ H, Licensed v (f y) H →
          Owns P v (stage (lift f σ) i (Z.map f) H) true (row φ) → Win P v) → Win P w

def Present (w : World) (x : ℕ) (σ : Store) :=
  ready x σ ∧ Safe w x σ

theorem Present.sub (h : Present w x σ) (ρ : Env) : Present w x (σ.subst (Env.read ρ)) :=
  ⟨h.1.sub _,h.2.sub _⟩

theorem Present.up (h : Present w x σ) (z : Lane w a x D e y) : Present w y σ :=
  ⟨h.1.later z.sides.lt.le,h.2.higher z.sides z.late.start.access⟩

theorem Present.travel (h : Present w x σ) (l : Posture w a x) (t : Travel w a D v f) :
    Present v (f x) (lift f σ) :=
  ⟨h.1.move t.mono,h.2.travel (t.safe l.start.earlier l.start.available.lt)⟩

theorem Present.num (h : Present w x σ) (i j) : Present w x (putN σ i j) :=
  ⟨h.1,h.2.num i j⟩

theorem Present.real (h : Present w x σ) (i : ℕ) {X : RealName}
    (z : X.ok x) : Present w x (putR σ i X) := by
  refine ⟨⟨?_,h.1.2⟩,h.2.real i (RealName.sort.later z h.2.2.2.1.lt.le)⟩
  intro j
  by_cases r : j = i
  · simp only [putR,r,update_self]; exact z
  simp only [putR,update_of_ne r]; exact h.1.1 _

theorem Present.ord (h : Present w x σ) (i : ℕ) (z : Licensed w x Z) :
    Present w x (putC σ i Z) := by
  have p : ready x (putC σ i Z) := by
    refine ⟨h.1.1,?_⟩
    intro j
    by_cases r : j = i
    · simp only [putC,r,update_self]; exact z.1
    simp only [putC,update_of_ne r]; exact h.1.2 _
  refine ⟨p,p.later h.2.2.2.1.lt.le,h.2.2.1,h.2.2.2.1,?_⟩
  intro j
  by_cases r : j = i
  · simp only [putC,r,update_self]; exact z.2
  simp only [putC,update_of_ne r]; exact h.2.2.2.2 _

theorem Present.license (h : Present w x σ) (j : ℕ) : Licensed w x (σ.ord j) :=
  ⟨h.1.2 j,h.2.2.2.2 j⟩

#print axioms Present.ord
#print axioms section_install

end

end Value

end Run

end OneY.WeakTR
