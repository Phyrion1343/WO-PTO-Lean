import OneYTruth.Gap.Eliminate
import OneYTruth.Gap.DomainProof

/-!
# WO spectrum in the original thin language

The index i denotes external dimension i+1. No arithmetic core or
test-definition axioms occur in the theory on the left. Declared domains
are allowed to be empty and finite as well as infinite. The formulas
require strict linearity there and prohibit coded descents.
-/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct Descent

def wo (A : Declared.Order) : Formula :=
  Eliminate.translate (tr (declaredWO A.dom A.rel))

theorem original (A : Declared.Order) : TestExtension.Original (wo A) :=
  Eliminate.original _

theorem first (A : Declared.Order) : (wo A).firstOrder :=
  Eliminate.first (tr_pure _)

def proves (i : ℕ) (A : Declared.Order) : Prop :=
  Derives (Readback.thin ∅) (Thin.theory true i) (wo A)

def types (i : ℕ) : Set Ordinal.{0} := {α | ∃ A, proves i A ∧ A.otp = α}

noncomputable def pto (i : ℕ) := sSup (types i)

theorem proves_iff (i : ℕ) (A : Declared.Order) :
    proves i A ↔ Declared.proves (Defined.axioms true i) A :=
  (Eliminate.derives _).symm

theorem types_eq (i : ℕ) : types i = Declared.types (Defined.axioms true i) := by
  ext α
  exact exists_congr fun A => and_congr (proves_iff i A) Iff.rfl

theorem pto_eq (i : ℕ) : pto i = Declared.pto (Defined.axioms true i) :=
  congrArg sSup (types_eq i)

theorem valid_wo {U : Type} {V : ℕ → U → U → Prop} {i : ℕ}
    (M : Thin.Model true i V) (A : Declared.Order) :
    Valid V (fun _ => True) (wo A) ↔
      IsStrictTotalOrder {x // Descent.inside (Eliminate.relation M.toHeadData) A.dom x}
        (fun x y => Eliminate.relation M.toHeadData A.rel x.val y.val) ∧
      OnDomain (Eliminate.relation M.toHeadData) (Reals V) A.dom A.rel := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N,g⟩ := Eliminate.expanded M
  have m : ModelOf paBase (Eliminate.relation M.toHeadData) (Reals V) := by
    rw [← Eliminate.tests_eq]
    exact g.frame.aca
  letI : Nonempty (Num V) := g.frame.sorts.num
  rw [wo,Eliminate.tr_valid M]
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty (Num V)›
    obtain ⟨P,a⟩ := m.existsSet
    exact (declared_real m _ _).mp (h (fun _ => x) (fun _ => P) (fun _ => a))
  · exact fun h _ _ _ => (declared_real m _ _).mpr h

theorem comparison
    (low : ∀ i r, Defined.Tables true i (i+1) r)
    (high : ∀ i, Readback.Interprets (Defined.axioms true i) (theoryAt (i+2))) :
    (∀ i, b (i+2) ≤ pto i ∧ pto i ≤ b (i+3) ∧ pto i < omegaType) ∧
      (⨆ i, pto i) = omegaType := by
  simp_rw [pto_eq]
  exact Declared.bounds low high

#print axioms original
#print axioms proves_iff
#print axioms valid_wo
#print axioms comparison
end OmegaY.PTO.Gap.Original
