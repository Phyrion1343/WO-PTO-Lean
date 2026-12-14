import OneYTruth.Gap.CofinalRows
import OneYTruth.Gap.HullListings
import OneYTruth.Gap.RowRecRows

/-!
# Unconditional lower bound for the supremum of the original G_k

For each price arity k the row construction uses a packet of dimension
k+2. Consequently this gives cofinality without the stronger pointwise
strict lower bound of the Gap manuscript. The WO judgments use the bare
set language, and the positive dimension convention is G_(i+1) at i.
-/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

theorem reflection (k r : ℕ) : BuildRows k r := by
  intro U V M A P D h
  exact RowRec.rows M P D h r

theorem enumeration (k : ℕ) : BuildListings k := by
  intro U V M
  exact HullCatalog.listings M.toHeadData M.hc M.vl

theorem scheme (k r : ℕ) :
    Derives outer (Defined.axioms true (k+1)) (tr (Sentence.scheme k r)) :=
  BuildRows.proof (reflection k r) (enumeration k)

theorem lower_witness (k r : ℕ) :
    ∃ A, proves (k+1) A ∧ Ordinal.type (Fair.Lt k r) ≤ A.otp := by
  obtain ⟨P,h,u⟩ := Reduct.lower (scheme k r)
  exact ⟨_,(proves_iff _ _).mpr (Declared.accepts P h),u.trans (Declared.full_le P)⟩

theorem seed_le (k : ℕ) : b (k+1) ≤ pto (k+1) :=
  lower_shift k (reflection k) (enumeration k)

theorem omega_le_sup : omegaType ≤ ⨆ i, pto i :=
  cofinal (fun k => reflection (k+1)) (fun k => enumeration (k+1))

theorem of_upper (high : ∀ i A, proves i A → A.otp ≤ omegaType) :
    (⨆ i, pto i) = omegaType :=
  sup_of_spectra omega_le_sup high

#print axioms scheme
#print axioms lower_witness
#print axioms seed_le
#print axioms omega_le_sup
#print axioms of_upper
end OmegaY.PTO.Gap.Original
