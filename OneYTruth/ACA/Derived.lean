import OneYTruth.ACA.TruthGuard
import OneYTruth.ACA.CertifiedRelation
import OneYTruth.ACA.RawPA

/-! Exact suprema for the two schemes in a recursive presentation.
The elimination theorem also covers arbitrary extra axiom sets. -/
namespace OneY.PairPTO.ACA.Second
open Calibration
open Ordinal

theorem truthGuard : TruthGuard :=
  truthGuard_of_relations Raw.certified_relation

theorem both_raw :
    woPTO (theory rawBase) (Set.range F) = type OneY.Numeric.GeneratedLt ∧
    woPTO (theory rawBase) (Set.range G) = type OneY.Numeric.GeneratedLt :=
  both_pto_of_guard truthGuard

def aca₀ := theory paBase

theorem cofinal_proofs {B : Set Formula} (sub : rawBase ⊆ B)
    {Γ : Set Formula} {A : Presentation} (ns : NoSearch A.index)
    (d : Proven arithmeticTruth Γ A) :
    ∃ T, Proven (theory B) Γ T ∧ A.otp ≤ T.otp := by
  obtain ⟨T,u,t⟩ := eliminate truthGuard ns d
  refine ⟨T,?_,t⟩
  apply complete
  intro N i W D non ax hy
  apply sound u _ hy
  intro φ e
  apply ax
  cases e with
  | number v => exact .number (sub v)
  | induction => exact .induction
  | comp a f => exact .comp a f

/-- No calibration assumption. Applies also to intermediate first-order
theories between the elementary program laws and true arithmetic. -/
theorem exact_schemes {B : Set Formula} (h : Correct B) (sub : rawBase ⊆ B) :
    woPTO (theory B) (Set.range F) = type OneY.Numeric.GeneratedLt ∧
    woPTO (theory B) (Set.range G) = type OneY.Numeric.GeneratedLt := by
  constructor
  · refine exact_of_lower (both_upper h).1 pair_cofinal fun n =>
      cofinal_proofs sub ?_ (reflection_lower n)
    unfold pair
    apply Presentation.family_noSearch
  · refine exact_of_lower (both_upper h).2 geom_cofinal fun n =>
      cofinal_proofs sub ?_ (geometric_lower n)
    unfold geom
    apply Presentation.family_noSearch

theorem both_aca₀ :
    woPTO aca₀ (Set.range F) = type OneY.Numeric.GeneratedLt ∧
    woPTO aca₀ (Set.range G) = type OneY.Numeric.GeneratedLt :=
  exact_schemes pa_correct pa_extends

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.truthGuard
#print axioms OneY.PairPTO.ACA.Second.both_raw
#print axioms OneY.PairPTO.ACA.Second.both_aca₀
