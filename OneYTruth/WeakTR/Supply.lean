import OneYTruth.WeakTR.Setup

/-! Removing a uniformly realizable premise before choosing the initial chain. -/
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

def Supplies (P : Presentation) (φ : Source.Form) :=
  ∃ n d : ℕ, ∀ {D}, d ≤ D → ∀ {w a σ}, Safe w a σ → Fuel a D n w →
    Owns P w σ false φ → Win P w

theorem Last.remove (t : Short D Γ) (b : φ.shape.depth ≤ D)
    (u : ∀ {w a σ}, Safe w a σ → Fuel a D i w → Owns P w σ false φ → Win P w)
    (l : Last P (⟨true,ρ,φ⟩ :: Γ) D n) : Last P Γ D (max n i+1) := by
  intro w a σ h c z m
  apply Value.split (h.sub (Env.read ρ)) c b
  · intro v f s r y
    exact l (h.advance s) (r.lower (le_max_left _ _)) (z.move s) ((m.move h t s).add y)
  intro v f s r y
  exact u ((h.advance s).sub _) (r.lower (le_max_right _ _)) y

def Prepared (P : Presentation) (Γ : Sheet) := ∀ n d, PreparedFor P Γ n d

theorem Prepared.cons (p : Prepared P Γ) (s : Supplies P φ) (ρ : Env) :
    Prepared P (⟨true,ρ,φ⟩ :: Γ) := by
  obtain ⟨i,j,u⟩ := s
  intro n d
  obtain ⟨D,M,N,b,r⟩ := p (max n i+1) (max (max d j) (max (depth Γ) φ.shape.depth))
  refine ⟨D,M,N,by omega,?_⟩
  intro w L f e h x t l
  exact r w L f e h x t (l.remove ((short Γ).mono (by omega)) (by omega) (u (by omega)))

theorem Prepared.nil (P : Presentation) : Prepared P [] := emptyPrepared P

theorem Prepared.append (p : Prepared P Γ) (s : ∀ t ∈ H, t.sign = true ∧ Supplies P t.form) :
    Prepared P (H ++ Γ) := by
  induction H with
  | nil => exact p
  | cons a H ih =>
    obtain ⟨b,x,u⟩ := a
    obtain ⟨rfl,e⟩ := s _ List.mem_cons_self
    exact (ih fun _ i => s _ (List.mem_cons_of_mem _ i)).cons e x

#print axioms Prepared.cons

end

end Value

end Run

end OneY.WeakTR
