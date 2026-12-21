import OneYTruth.WeakTR.FillNames

/-! Closing the upper-bound proof from a uniform realizer of one flat recursion at any requested finite depth. -/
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

variable {U : Service P D n}

theorem RecordAt.fill (h : RecordAt U w a x σ j)
    (d : Lanes w a x D N) (c : Fuel a D (k+N*max n 6) w)
    (next : ∀ {v a y τ}, RecordAt U v a y τ (j+N) → Fuel a D k v → Win P v) :
    Win P w := by
  induction N generalizing w a x σ j with
  | zero => exact next h (c.lower (Nat.le_add_right _ _))
  | succ N ih =>
    obtain ⟨e,y,l,t⟩ := d
    rw [Nat.succ_mul,← Nat.add_assoc] at c
    apply h.one l t c
    intro v b z τ l' r q
    apply ih r l' q
    rw [show j+1+N = j+N.succ by omega]
    exact next

theorem registered (build : ∀ D, ∃ n, Nonempty (Service P D n))
    (g : Register Γ) : Prepared P Γ := by
  obtain ⟨m,l⟩ := Book.bound Γ
  intro k d
  let D := max (depth Γ) d
  obtain ⟨n,⟨U⟩⟩ := build D
  refine ⟨D,m*width D+1,2*D+4,le_max_right _ _,?_⟩
  intro w L f len r i z b
  obtain ⟨a,x,u,t⟩ := entrance r (Nat.lt_succ_self _) len
  have v := u.base
  have p : ready x (emptyStore P i) := ⟨fun _ => RealName.present _,fun _ _ _ _ => rfl⟩
  have h : RecordAt U w a x (emptyStore P i) 0 := by
    refine ⟨v,⟨p,p.later v.start.access.lt.le,v.base,v.start.access,?_⟩,⟨rfl,z⟩,?_⟩
    · exact fun _ => ⟨trivial,v.base⟩
    exact fun _ _ t => (Nat.not_lt_zero _ t).elim
  apply h.fill (k:=k) u (t _)
  intro v a y σ h' c
  rw [Nat.zero_add] at h'
  exact b h'.high c h'.init (h'.done g ((short Γ).mono (le_max_left _ _)) l)

theorem via_service (build : ∀ P D, ∃ n, Nonempty (Service P D n)) :
    pto false ≤ rho point :=
  plain_upper fun P _ g => registered (build P) g

#print axioms via_service

end

end Value

end Run

end OneY.WeakTR
