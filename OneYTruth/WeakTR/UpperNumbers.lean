import OneYTruth.WeakTR.Accuracy

/-! Equality and the arithmetic base in the upper-bound interpretation. -/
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


open ACA.Second

theorem accurateNumbers (P : Presentation) (p : Formula) (a : p.firstOrder) :
    Accurate P (F.numbers p) (fun x => p.forget.Real ACA.standard (fun _ => False) x) := by
  induction p with
  | eq i j => exact accurateNum P i j
  | rel t i j => exact accurateTest P t i j
  | mem | exSet => exact a.elim
  | neg _ ih => exact (ih a).neg
  | and _ _ ih jh => exact (ih a.1).both (jh a.2)
  | ex i _ ih => exact (ih a).ex i

theorem suppliesPA (P : Presentation) {p : Formula} (h : p ∈ paBase) : Supplies P (F.numbers p) :=
  (accurateNumbers P p (pa_correct _ h).1).supplies (pa_correct _ h).2

theorem suppliesRefl (P : Presentation) (x : ℕ) : Supplies P (equ x x) :=
  (accurateNum P x x).supplies fun _ => rfl

theorem suppliesSymm (P : Presentation) (x y : ℕ) : Supplies P ((equ x y).imp (equ y x)) :=
  ((accurateNum P x y).imp (accurateNum P y x)).supplies fun _ e => e.symm

theorem suppliesTrans (P : Presentation) (x y z : ℕ) :
    Supplies P ((equ x y).imp ((equ y z).imp (equ x z))) :=
  ((accurateNum P x y).imp ((accurateNum P y z).imp (accurateNum P x z))).supplies
    fun _ v w => v.trans w

theorem suppliesTest (P : Presentation) (t x y z w : ℕ) :
    Supplies P ((equ x y).imp ((equ z w).imp ((tst t x z).iff (tst t y w)))) := by
  have l := accurateTest P t x z
  have r := accurateTest P t y w
  apply ((accurateNum P x y).imp ((accurateNum P z w).imp
    ((l.imp r).both (r.imp l)))).supplies
  intro σ p q
  rw [p,q]
  exact ⟨id,id⟩
#print axioms suppliesPA
#print axioms suppliesTest


end

end Value

end Run

end OneY.WeakTR
