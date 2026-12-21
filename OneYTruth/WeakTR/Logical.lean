import OneYTruth.WeakTR.Instantiate

/-! Ground logical elimination, with a uniform cost independent of later substitutions. -/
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

def Solves (P : Presentation) (Γ H : Sheet) (n : ℕ) :=
  ∀ {D}, Short D Γ → Short D H → ∀ {w a σ}, Safe w a σ → Fuel a D n w →
    Holds P w σ Γ → Holds P w σ H → Win P w

theorem arrowCase {J : Sheet}
    (e : (⟨true,ρ,.imp φ ψ⟩ : Book.Line) ∈ Γ)
    (left : Solves P (⟨false,ρ,φ⟩ :: Γ) H i)
    (right : Solves P (⟨true,ρ,ψ⟩ :: Γ) J j) :
    Solves P Γ (H ++ J) (max i j+2) := by
  intro D t l w a σ k c u h
  have b : max φ.shape.depth ψ.shape.depth + 1 ≤ D := t _ e
  have r : φ.shape.depth ≤ D := by omega
  have z : ψ.shape.depth ≤ D := by omega
  have m := u _ e
  apply Value.split (k.sub (Env.read ρ)) c r
  · intro v f d g y
    have k' := k.advance d
    have h' := h.move k l d
    have u' := u.move k t d
    apply Value.split (k'.sub (Env.read ρ)) g z
    · intro o f' d' g' x
      exact right (t.add z) (fun _ e => l _ (List.mem_append_right _ e))
        (k'.advance d') (g'.lower (le_max_right _ _)) ((u'.move k' t d').add x)
        (fun _ e => h'.move k' l d' _ (List.mem_append_right _ e))
    intro o f' d' _ x
    exact Owns.arrow (u'.move k' t d' _ e) (y.move (k'.sub _) r d') x
  intro v f d g x
  exact left (t.add r) (fun _ e => l _ (List.mem_append_left _ e))
    (k.advance d) (g.lower ((le_max_left _ _).trans (Nat.le_succ _)))
    ((u.move k t d).add x) (fun _ e => h.move k l d _ (List.mem_append_left _ e))

theorem denyCase (e : (⟨false,ρ,.imp φ ψ⟩ : Book.Line) ∈ Γ)
    (rest : Solves P (⟨true,ρ,φ⟩ :: ⟨false,ρ,ψ⟩ :: Γ) H n) :
    Solves P Γ H (n+1) := by
  intro D t l w a σ k c u h
  have b : max φ.shape.depth ψ.shape.depth + 1 ≤ D := t _ e
  apply Owns.deny (u _ e) (k.sub _) c (t _ e)
  intro v f d g x y
  exact rest ((t.add (by omega)).add (by omega)) l (k.advance d) g
    (((u.move k t d).add y).add x) (h.move k l d)

theorem instCase (e : (⟨true,ρ,.all S x φ⟩ : Book.Line) ∈ Γ) (s : S ≠ .ord)
    (rest : Solves P (⟨true,Env.put ρ S x y,φ⟩ :: Γ) H n) :
    Solves P Γ H (n+1) := by
  intro D t l w a σ k c u h
  have b : φ.shape.depth+1 ≤ D := t _ e
  have r : φ.shape.depth ≤ D := Nat.le_of_succ_le b
  apply Value.split (k.sub (Env.read (Env.put ρ S x y))) c r
  · intro v f d g x
    exact rest (t.add r) l (k.advance d) g ((u.move k t d).add x) (h.move k l d)
  intro v f d _ x'
  exact Owns.inst (y:=y) (u.move k t d _ e) s (k.advance d).1 x'

theorem counterCase (e : (⟨false,ρ,.all S x φ⟩ : Book.Line) ∈ Γ) (s : S ≠ .ord)
    (rest : Solves P (⟨false,seatPick ρ S x φ,φ⟩ :: Γ) H n) :
    Solves P Γ (⟨true,seatPick ρ S x φ,.imp φ (.all S x φ)⟩ :: H) (n+1) := by
  intro D t l w a σ k c u h
  have b : φ.shape.depth+1 ≤ D := t _ e
  have r : φ.shape.depth ≤ D := Nat.le_of_succ_le b
  apply Value.split (k.sub (Env.read (seatPick ρ S x φ))) c r
  · intro v f d _ y
    exact Owns.arrow (h.move k l d _ List.mem_cons_self) y
      (Owns.atPick (u.move k t d _ e) s)
  intro v f d g y
  exact rest (t.add r) (fun _ m => l _ (List.mem_cons_of_mem _ m))
    (k.advance d) g ((u.move k t d).add y)
    (fun _ m => h.move k l d _ (List.mem_cons_of_mem _ m))

#print axioms arrowCase
#print axioms counterCase

end

end Value

end Run

end OneY.WeakTR
