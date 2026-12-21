import OneYTruth.WeakTR.Compiler

/-! A counterexample to well-foundedness is a nonempty set with no minimal element. The chosen name is free in the ground proof. -/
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

def noMember (i : ℕ) : Source.Form := (bit i 0).neg
def predecessor (j : ℕ) : Source.Form := (tst j 1 0).imp (noMember 1)
def noneEarlier (j : ℕ) : Source.Form := .all .num 1 (predecessor j)
def progress (j : ℕ) : Source.Form := (noneEarlier j).imp (noMember 0)
def noMinimum (j : ℕ) : Source.Form := .all .num 0 (progress j)
def game (P : Presentation) : Sheet :=
  [⟨true,0,bit 0 0⟩,⟨true,0,noMinimum (ACA.indexOf P.index)⟩]

theorem low_game (P : Presentation) : Clean (game P) := by
  exact Clean.add (Clean.add (by simp [Clean])
    (.num 0 (.imp (.num 1 (.imp (.tst ..) (.neg (.bit ..)))) (.neg (.bit ..))))) (.bit ..)

theorem no_counterexample {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O]
    {B : Structure N R O} (s : Flat.Standard B) (P : Presentation)
    (h : ACA.Induct B.sets (B.test (ACA.indexOf P.index))) (v : Val N R O)
    (e : B.holds v (bit 0 0)) (g : B.holds v (noMinimum (ACA.indexOf P.index))) : False := by
  have t : B.sets (fun n => ¬ B.mem n (v.real 0)) := by
    simpa [Frame.holds,Frame.atom,bit,F.neg,F.bot] using s.comp v 0 (Low.neg (Low.bit 0 0))
  have a : ∀ x, (∀ y, B.test (ACA.indexOf P.index) y x → ¬B.mem y (v.real 0)) →
      ¬B.mem x (v.real 0) := by
    simpa [noMinimum,progress,noMember,noneEarlier,predecessor,Frame.holds,Frame.atom,tst,bit,
      F.neg,F.bot] using g
  exact h _ t a (v.num 0) e

theorem game_proof (h : proves false P) : Proof (game P) := by
  by_contra e
  let c : Book.State := ⟨game P,e⟩
  obtain ⟨M,m⟩ := start c
  let E := Flat.law M.model
  let s := Flat.normalize_flat M.model
  let v := Env.read (0 : Env)
  have low (φ : Source.Form) (l : (⟨true,0,φ⟩ : Book.Line) ∈ game P) :
      E.norm.holds (E.env v) φ := by
    have z := low_game P _ l
    have t := Claim.pos.mp (M.correct φ z _ true ⟨c,m,l⟩)
    exact (E.holds φ v).mpr (((repackMap M.term).holds z.proper v).mpr t)
  exact no_counterexample s P ((Flat.iff_basis P).mp h _ s.basis) _ (low _ List.mem_cons_self)
    (low _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem play (h : proves false P) :
    ∃ (H : Sheet) (n : ℕ), Listed H ∧ Solves P (game P) H n :=
  logic P (game_proof h) (low_game P)

#print axioms play

end

end Value

end Run

end OneY.WeakTR
