import OneYTruth.OmegaPTO.ZeroExact

/-! Bounds for every fixed key arity including zero. -/
namespace OmegaY.PTO
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second
open Fair.Code (presentation primitive otp)
open Sentence (scheme)

theorem fair_bound_all (K r : Nat) : epsilonAbove (presentation K r).otp ≤ scale K := by
  cases K with
  | zero =>
    apply epsilonAbove_le _ Zero.epsilon
    rw [Zero.exact_scale]
    exact Zero.fair_lt r
  | succ K => exact (fair_bound K r).le

theorem upper_all (K : Nat) : woPTO aca₀ (theoryAt K) ≤ scale K :=
  csSup_le' (scheme_bound pa_correct (fair_sat K) (fair_bound_all K))

theorem exact_by_interpretation {K : Nat} {H : Nat → Formula}
    (i : Interpretation H (presentation K)) :
    woPTO aca₀ (Set.range H) = scale K ∧ woPTO strongBase (Set.range H) = scale K := by
  apply i.exact_of_bounds _ (fair_bound_all K)
  intro c h
  apply (fair_otp_lub _).2
  rintro _ ⟨r,rfl⟩
  exact h r

theorem exact_orders (K : Nat) :
    woPTO aca₀ (orderTheory K) = scale K ∧ woPTO strongBase (orderTheory K) = scale K :=
  exact_by_interpretation (H:=orderScheme K)
    ⟨wo_realized _,primitive _,fun r => Derives.hyp ⟨r,rfl⟩⟩

theorem zero_orders : woPTO aca₀ (orderTheory 0) = seedRank 2 :=
  (exact_orders 0).1.trans Zero.exact_scale

theorem zero_upper : woPTO aca₀ (theoryAt 0) ≤ seedRank 2 :=
  (upper_all 0).trans_eq Zero.exact_scale

theorem fixed_calibration {K : Nat} (l : DerivableOrders K) :
    woPTO aca₀ (theoryAt K) = scale K ∧ woPTO strongBase (theoryAt K) = scale K :=
  exact_by_interpretation (H:=scheme K) ⟨fair_sat _,primitive _,l⟩

theorem exact_seed_of_seven {K : Nat} (l : DerivableOrders K)
    (s : ∀ r, Seven K (2*(r+1)+1)) :
    woPTO aca₀ (theoryAt K) = b (K+1) ∧ woPTO strongBase (theoryAt K) = b (K+1) := by
  rw [← Fair.scale_eq_of_seven K s]
  exact fixed_calibration l

theorem omega_le_all_orders :
    omegaType ≤ woPTO strongBase (⋃ k, orderTheory k) :=
  omegaType_le_scales.trans_eq all_orders_exact.2.symm

end OmegaY.PTO
#print axioms OmegaY.PTO.upper_all
#print axioms OmegaY.PTO.exact_orders
#print axioms OmegaY.PTO.zero_orders
#print axioms OmegaY.PTO.exact_seed_of_seven

