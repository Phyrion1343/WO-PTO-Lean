import OneYTruth.WeakTR.ClauseProof

/-! Uniform implementation of all ground steps. The no-choice upper bound has no realizability assumptions. -/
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

variable {Z W : ClassName}

variable {e : Entry}

def Announced (P : Presentation) (D : ℕ) (w : World) (a : ℕ) (σ : Store)
    (φ : Source.Form) (Z : ClassName) :=
  ∃ b, Public w a D σ φ b ∧ Z = keyClass P (widthOf φ) φ σ b

theorem Announced.move (m : Announced P D w a σ φ Z) (t : Travel w a D v f) :
    Announced P D v (f a) (lift f σ) φ (Z.map f) := by
  obtain ⟨b,u,rfl⟩ := m
  exact ⟨f b,u.move t,key_map _ _ _ _ _ _⟩

theorem announce (p : Lane w a x D e y) (r : ready x σ) (h : Safe w x σ)
    (b : Body φ) (d : (row φ).shape.depth ≤ D) (P : Presentation) :
    ∃ Z, Licensed w y Z ∧ Announced P D w a σ φ Z := by
  have o := p.old.start
  have u := p.active
  have j := p.gap
  have s := full_lt p.late.start.earlier
  have q := full_lt p.bound
  refine ⟨keyClass P (widthOf φ) φ σ e.T,
    ⟨key_ok (r.later p.sides.lt.le) p.bound.lt _ _ _,p.bound,q⟩,
    e.T,⟨h.higher o.earlier o.available,⟨e,u,(read_ok r).later p.early.le,rfl⟩,
      by omega, (iff_depth (depth_body (row_depth d).2.2)).2,b⟩,rfl⟩

theorem readStep (p : Lane w a x D e y) (r : ready x σ) (h : Safe w x σ)
    (d : (row φ).shape.depth ≤ D) (s : Announced P D w a σ φ Z) (z : Licensed w x Z)
    (i j : ℕ) (c : Fuel a D (j+63) w)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D j v →
      ∀ H, Licensed v (f y) H →
        Owns P v (stage (lift f σ) i (Z.map f) H) true (row φ) → Win P v) :
    Win P w := by
  obtain ⟨b,pub,rfl⟩ := s
  apply Value.split (pub.safe P i) c d
  · intro v f t q u
    have l := Travel.one t
    have a₀ := p.move l
    have z₀ := z.2.move (l.image p.old.start.access.lt).map (Nat.lt_succ_self _)
    have r₀ := (r.move l.mono).later a₀.sides.lt.le
    let Z₀ := (keyClass P (widthOf φ) φ σ b).map f
    refine rest v f l (q.lower (by omega))
      (restrictTo (Diagram.read (lift f σ)) Z₀ i)
      ⟨restrict_ok (read_ok r₀) (fun g j e => z.1.move t.mono _ _ (e.short a₀.sides.lt.le)) i,
        ⟨⟨trivial,(z₀.higher a₀.sides).anchors⟩,max_le a₀.late.base (z₀.higher a₀.sides).low⟩⟩ ?_
    rw [now,placed_map] at u
    exact u
  intro v f t q u
  rw [now_map] at u
  exact (pub.move (.one t)).clause d (q.lower (by omega)) u

def service (P : Presentation) (D : ℕ) : Service P D 63 where
  valid := Announced P D
  relocate := Announced.move
  publish p r h b d := announce p r h b d P
  read p r h _ d s z := readStep p r h d s z

theorem no_choice_upper : pto false ≤ rho point :=
  via_service fun P D => ⟨63,⟨service P D⟩⟩

#print axioms no_choice_upper

end

end Value

end Run

end OneY.WeakTR
