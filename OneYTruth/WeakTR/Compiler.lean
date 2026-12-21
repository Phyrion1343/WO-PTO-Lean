import OneYTruth.WeakTR.Logical

/-! All calls of a finite two-sorted proof can use a single bounded reserve, given the finite source clauses. -/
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

theorem logic (P : Presentation) (h : Proof Γ) (a : Clean Γ) :
    ∃ (H : Sheet) (n : ℕ), Listed H ∧ Solves P Γ H n := by
  induction h with
  | close e =>
    exact ⟨[],0,by simp [Listed],by intro _ _ _ _ _ _ _ _ u _; exact u.close a e⟩
  | @use Γ σ p c _ ih =>
    obtain ⟨H,n,l,r⟩ := ih (a.add c.low)
    refine ⟨⟨true,σ,p⟩ :: H,n,?_,?_⟩
    · intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨rfl,c⟩
      exact l _ m
    intro D t b w j v k g u y
    exact r (t.add (b _ List.mem_cons_self)) (fun _ l => b _ (List.mem_cons_of_mem _ l)) k g
      (u.add (y _ List.mem_cons_self)) (fun _ l => y _ (List.mem_cons_of_mem _ l))
  | arrow e _ _ left right =>
    obtain ⟨lp,lq⟩ := both (a _ e)
    obtain ⟨H,i,l,r⟩ := left (a.add lp)
    obtain ⟨K,j,u,w⟩ := right (a.add lq)
    exact ⟨H ++ K,_,fun t m => (List.mem_append.mp m).elim (l t) (u t),arrowCase e r w⟩
  | deny e _ ih =>
    obtain ⟨lp,lq⟩ := both (a _ e)
    obtain ⟨H,n,l,r⟩ := ih ((a.add lq).add lp)
    exact ⟨H,_,l,denyCase e r⟩
  | inst y e _ ih =>
    obtain ⟨t,p⟩ := parts (a _ e)
    obtain ⟨H,n,l,r⟩ := ih (a.add p)
    exact ⟨H,_,l,instCase e t r⟩
  | @counter Γ σ s x p e _ ih =>
    obtain ⟨t,b⟩ := parts (a _ e)
    obtain ⟨H,n,l,r⟩ := ih (a.add b)
    refine ⟨_,_,?_,counterCase e t r⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨rfl,.choose σ s x t b⟩
    exact l _ m

def depth (Γ : Sheet) := (Γ.map fun t => t.form.shape.depth).sum

theorem short (Γ : Sheet) : Short (depth Γ) Γ :=
  fun _ h => List.single_le_sum (fun a _ => Nat.zero_le a) _ (List.mem_map_of_mem h)

theorem compile (h : proves false P) :
    ∃ (H : Sheet) (n : ℕ), Listed H ∧ Solves P (target P) H n := by
  apply logic P ((exact_proof _).mp h)
  intro t a
  obtain rfl := List.mem_singleton.mp a
  exact .numbers _

theorem run_book (h : proves false P) :
    ∃ (H : Sheet) (n B : ℕ), Listed H ∧ ∀ {D}, B ≤ D → ∀ {w a σ},
      Safe w a σ → Fuel a D n w → Holds P w σ (target P) → Holds P w σ H → Win P w := by
  obtain ⟨H,n,l,m⟩ := compile h
  refine ⟨H,n,max (depth (target P)) (depth H),l,?_⟩
  intro D b
  exact m ((short _).mono ((le_max_left _ _).trans b))
    ((short _).mono ((le_max_right _ _).trans b))

#print axioms compile
#print axioms run_book

end

end Value

end Run

end OneY.WeakTR
