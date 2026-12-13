import OneYTruth.OmegaPTO.FairProgram
import OneYTruth.OmegaPTO.FormulaFair
import OneYTruth.OmegaPTO.Calibration

/-! Concrete ACA₀ instances. The order and atom tests are those of the
actual fair run. We distinguish adjoining its WO statements from adjoining
the reflection axioms. -/
namespace OmegaY.PTO
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second
open Fair.Code (presentation primitive otp pr_held)
open Sentence (scheme)

def theoryAt (K : Nat) : Set Formula := Set.range (scheme K)
def unionTheory : Set Formula := ⋃ K, theoryAt K

noncomputable def orderScheme (K r : Nat) := wo (presentation K r).index
noncomputable def orderTheory (K : Nat) : Set Formula := Set.range (orderScheme K)

theorem fair_sat (K : Nat) : Realized (scheme K) (presentation K) :=
  Sentence.fair_realized (fun _ => rfl) (fun r => by
    intro A _ m i q x y
    exact pr_held K r)

theorem fair_otp_lub (K : Nat) :
    IsLUB (Set.range fun r => (presentation K r).otp) (scale K) := by
  simp_rw [otp]
  exact scale_lub _

theorem fair_bound (K r : Nat) :
    epsilonAbove (presentation (K+1) r).otp < scale (K+1) :=
  (Fair.next_band K r).trans_le ((Fair.fair_lub _).1 ⟨r+1,rfl⟩)

theorem fair_order_exact (K : Nat) :
    woPTO aca₀ (orderTheory (K+1)) = scale (K+1) ∧
    woPTO strongBase (orderTheory (K+1)) = scale (K+1) := by
  have i : Interpretation (orderScheme (K+1)) (presentation (K+1)) :=
    ⟨wo_realized _,primitive _,fun r => Derives.hyp ⟨r,rfl⟩⟩
  apply i.exact_of_bounds _ (fun r => (fair_bound K r).le)
  intro c h
  apply (fair_otp_lub _).2
  rintro _ ⟨r,rfl⟩
  exact h r

theorem strict_theory {K : Nat} {T : Presentation}
    (p : Proven aca₀ (theoryAt (K+1)) T) : T.otp < scale (K+1) := by
  obtain ⟨r,h⟩ := proof_bound pa_correct (fair_sat _) T p
  exact h.trans_lt (fair_bound K r)

theorem theory_le (K : Nat) : woPTO aca₀ (theoryAt (K+1)) ≤ scale (K+1) := by
  apply csSup_le'
  rintro _ ⟨T,p,rfl⟩
  exact (strict_theory p).le

theorem unary_upper :
    woPTO aca₀ (theoryAt 1) ≤ type OneY.Numeric.GeneratedLt :=
  (theory_le 0).trans_eq Unary.unary_scale

noncomputable def allScales := ⨆ k, scale k

theorem scale_le_all (K : Nat) : scale K ≤ allScales := Ordinal.le_iSup _ _

theorem all_bound (K r : Nat) : epsilonAbove (presentation K r).otp < allScales := by
  have le := (fair_otp_lub K).1 ⟨r,rfl⟩
  have a := epsilonAbove_le (le.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _)
  exact (a.trans_lt (scale_jump K)).trans_le (scale_le_all _)

theorem union_strict {T : Presentation} (p : Proven aca₀ unionTheory T) :
    T.otp < allScales := by
  have h : Realized (flatten scheme) (flatten presentation) :=
    fun M i l => fair_sat i.unpair.1 M i.unpair.2 l
  unfold unionTheory theoryAt at p
  rw [← flatten_eq] at p
  obtain ⟨i,t⟩ := proof_bound pa_correct h T p
  exact t.trans_lt (all_bound i.unpair.1 i.unpair.2)

theorem union_upper : woPTO aca₀ unionTheory ≤ allScales := by
  apply csSup_le'
  rintro _ ⟨T,p,rfl⟩
  exact (union_strict p).le

theorem union_exact_of_lower {H : Nat → Nat → Formula}
    (i : ∀ k, Interpretation (H k) (presentation k)) :
    woPTO aca₀ (⋃ k, Set.range (H k)) = allScales ∧
    woPTO strongBase (⋃ k, Set.range (H k)) = allScales := by
  rw [← flatten_eq]
  apply (Interpretation.of_union i).exact_of_bounds _ (fun n => (all_bound n.unpair.1 n.unpair.2).le)
  intro c h
  apply Ordinal.iSup_le_iff.mpr
  intro k
  apply (fair_otp_lub _).2
  rintro _ ⟨r,rfl⟩
  simpa [flatten] using h (Nat.pair k r)

theorem all_orders_exact :
    woPTO aca₀ (⋃ k, orderTheory k) = allScales ∧
    woPTO strongBase (⋃ k, orderTheory k) = allScales :=
  union_exact_of_lower (H:=orderScheme)
    (fun k => ⟨wo_realized _,primitive k,fun r => Derives.hyp ⟨r,rfl⟩⟩)

theorem omega_le_orders :
    omegaType ≤ woPTO aca₀ (⋃ k, orderTheory k) :=
  omegaType_le_scales.trans_eq all_orders_exact.1.symm

theorem oneY_orders :
    woPTO aca₀ (orderTheory 1) = type OneY.Numeric.GeneratedLt :=
  (fair_order_exact 0).1.trans Unary.unary_scale

def DerivableOrders (K : Nat) :=
  ∀ r, Proven arithmeticTruth (theoryAt K) (presentation K r)

theorem fixed_of_lower (K : Nat) (l : DerivableOrders (K+1)) :
    woPTO aca₀ (theoryAt (K+1)) = scale (K+1) ∧
    woPTO strongBase (theoryAt (K+1)) = scale (K+1) := by
  have i : Interpretation (scheme (K+1)) (presentation (K+1)) :=
    ⟨fair_sat _,primitive _,l⟩
  apply i.exact_of_bounds _ (fun r => (fair_bound K r).le)
  intro c h
  apply (fair_otp_lub _).2
  rintro _ ⟨r,rfl⟩
  exact h r

theorem union_of_lower (l : ∀ k, DerivableOrders k) :
    woPTO aca₀ unionTheory = allScales ∧ woPTO strongBase unionTheory = allScales :=
  union_exact_of_lower (H:=scheme) (fun k => ⟨fair_sat k,primitive k,l k⟩)

theorem full_of_lower_and_seven (l : ∀ k, DerivableOrders k)
    (s : ∀ k r, Seven k (2*(r+1)+1)) :
    woPTO aca₀ unionTheory = omegaType ∧ woPTO strongBase unionTheory = omegaType := by
  have e : allScales = omegaType := by
    rw [omegaType_eq]
    exact congrArg iSup (funext fun k => Fair.scale_eq_of_seven k (s k))
  rw [← e]
  exact union_of_lower l

end OmegaY.PTO

#print axioms OmegaY.PTO.fair_sat
#print axioms OmegaY.PTO.fair_order_exact
#print axioms OmegaY.PTO.omega_le_orders
#print axioms OmegaY.PTO.oneY_orders
#print axioms OmegaY.PTO.union_upper
#print axioms OmegaY.PTO.full_of_lower_and_seven
