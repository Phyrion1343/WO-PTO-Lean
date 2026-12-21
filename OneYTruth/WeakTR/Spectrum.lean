import OneYTruth.WeakTR.Limit
import OneYTruth.WeakTR.Source

/-! WO spectrum for actual programs and quantifier order at the proposed cut. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

variable {c : Bool}
def types (choice : Bool) : Set Ordinal.{0} := {x | ∃ P, proves choice P ∧ P.otp = x}
noncomputable def pto (choice : Bool) : Ordinal.{0} := sSup (types choice)

theorem bounded (choice : Bool) : BddAbove (types choice) := by
  apply (Ordinal.bddAbove_of_small (s := Set.range Presentation.otp)).mono
  rintro _ ⟨P,_,rfl⟩
  exact ⟨P,rfl⟩

theorem otp_le {P : Presentation} (h : proves c P) : P.otp ≤ pto c :=
  le_csSup (bounded c) ⟨P,h,rfl⟩

theorem pto_le {o : Ordinal.{0}} (h : ∀ P, proves c P → P.otp ≤ o) : pto c ≤ o := by
  apply csSup_le'
  rintro _ ⟨P,u,rfl⟩
  exact h P u

theorem add_order {P : Presentation} (h : proves false P) : proves true P := by
  apply (models_iff _ _).mpr
  intro B s
  apply (models_iff _ _).mp h B
  intro p a
  change Ax false p at a
  apply s
  change Ax true p
  cases a
  case global e => contradiction
  case natInd => exact Ax.natInd
  all_goals constructor <;> assumption

theorem sandwich : pto false ≤ pto true :=
  pto_le fun _ h => otp_le (add_order h)

/-- Only an external family of proofs is required. -/
theorem lower_iff :
    rho point ≤ pto c ↔ ∀ m, ∃ P, proves c P ∧ rho (term m) < P.otp := by
  constructor
  · intro l m
    by_contra! h
    have e : pto c ≤ rho (term m) := pto_le h
    exact (term_lt m).not_ge (l.trans e)
  intro h
  apply terms_lub.2
  rintro _ ⟨m,rfl⟩
  obtain ⟨P,p,l⟩ := h m
  exact l.le.trans (otp_le p)

/-- The stage may depend on the proof and on the particular index. -/
theorem below_iff (P : Presentation) :
    P.otp < rho point ↔ ∃ m, P.otp < rho (term m) := cofinal _

theorem upper (h : ∀ P, proves c P → ∃ m, P.otp ≤ rho (term m)) : pto c ≤ rho point := by
  apply pto_le
  intro P d
  obtain ⟨m,l⟩ := h P d
  exact l.trans (term_lt _).le

#print axioms sandwich
#print axioms lower_iff

end OneY.WeakTR.Source
