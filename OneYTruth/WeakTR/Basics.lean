import OneYTruth.WeakTR.Comprehension

/-! Every basic ground premise is uniformly available. Recursion and witness names are the only dependent premises. -/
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

theorem suppliesOcc (P : Presentation) (x y X Z : ℕ) :
    Supplies P ((equ x y).imp ((occ Z x X).iff (occ Z y X))) := by
  refine ⟨7,((equ x y).imp ((occ Z x X).iff (occ Z y X))).shape.depth,?_⟩
  intro D b w a σ h c d
  apply d.deny h c b
  intro v f m r t k
  by_cases e : Win P v
  · exact e
  have z : σ.num x = σ.num y := Claim.pos.mp (Owns.truth e t)
  apply Owns.iffN (φ:=occ Z x X) (ψ:=occ Z y X) k (h.advance m) r (depth_right b)
  · intro o g _ _ k₁ k₂
    change (((lift g (lift f σ)).ord Z).body id (σ.num x) ((lift g (lift f σ)).real X)).Has o at k₁
    rw [z] at k₁; exact k₂.contra k₁
  intro o g _ _ k₁ k₂
  change (((lift g (lift f σ)).ord Z).body id (σ.num y) ((lift g (lift f σ)).real X)).Has o at k₁
  rw [← z] at k₁; exact k₂.contra k₁


theorem basic (P : Presentation) (a : Flat.Law φ) (l : Low φ) : Supplies P φ := by
  cases a with
  | refl => exact suppliesRefl _ _
  | symm => exact suppliesSymm _ _ _
  | trans => exact suppliesTrans _ _ _ _
  | test => exact suppliesTest _ _ _ _ _ _
  | mem => exact suppliesMem _ _ _ _
  | occNum => exact suppliesOcc _ _ _ _ _
  | arithmetic d => exact suppliesPA P d
  | natInd => exact suppliesInd P
  | sets _ _ u v => exact suppliesSets _ _ _ u v
  | recurs =>
    cases l with
    | imp _ e =>
      cases e with
      | imp t _ => cases t

def Special (ρ : Env) (φ : Source.Form) :=
  (∃ σ S x p, S ≠ Kind.ord ∧ Low p ∧ ρ = seatPick σ S x p ∧ φ = p.imp (.all S x p)) ∨
  (∃ σ i p, Body p ∧ ρ = seat σ p i ∧ φ = row p)

def Register (Γ : Sheet) := ∀ t ∈ Γ, t.sign = true ∧ Special t.env t.form

theorem removeBasic (P : Presentation)
    (r : ∀ H, Register H → Prepared P H) (l : Listed Γ) : Prepared P Γ := by
  classical
  let F : Book.Line → Prop := fun x => Special x.env x.form
  let G := Γ.filter F
  let H := Γ.filter (fun x => ¬ F x)
  have g : Register G := by
    intro x t
    obtain ⟨u,v⟩ := List.mem_filter.mp t
    exact ⟨(l _ u).1,of_decide_eq_true v⟩
  have h : ∀ x ∈ H, x.sign = true ∧ Supplies P x.form := by
    rintro ⟨δ,σ,p⟩ t
    obtain ⟨u,v⟩ := List.mem_filter.mp t
    obtain ⟨s,d⟩ := l _ u
    refine ⟨s,?_⟩
    have n : ¬ Special σ p := of_decide_eq_true v
    change Clause σ p at d
    cases d with
    | basic _ a b => exact basic _ a b
    | choose _ _ _ a b => exact (n (.inl ⟨_,_,_,_,a,b,rfl,rfl⟩)).elim
    | step _ _ a => exact (n (.inr ⟨_,_,_,a,rfl,rfl⟩)).elim
  intro n d
  obtain ⟨D,M,N,b,c⟩ := ((r _ g).append h) n d
  refine ⟨D,M,N,b,?_⟩
  intro w L f a z i e k
  apply c w L f a z i e
  intro v x σ s t o j
  apply k s t o
  intro y u
  apply j
  by_cases p : F y
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨u,decide_eq_true p⟩)
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨u,decide_eq_true p⟩)

theorem plain_upper (r : ∀ P Γ, Register Γ → Prepared P Γ) : pto false ≤ rho point :=
  upperFrom fun P _ l => removeBasic P (r P) l

#print axioms basic
#print axioms plain_upper

end

end Value

end Run

end OneY.WeakTR
