import OneYTruth.OmegaPTO.FairEmbed
import OneYTruth.OmegaPTO.FairReflect
import OneYTruth.OmegaPTO.StaticUpper
import OneYTruth.OmegaPTO.Unary

/-! The fair order is exactly the least order type admitting a witness.
The forward comparison uses the actual seed and the actual fair order.
No assumption on the sentinel is used in that direction. -/
namespace OmegaY.PTO.Fair
open Ordinal OneY.PairPTO

theorem type_eq_mu (K r : Nat) : type (Lt K r) = mu K (r+1) := by
  apply le_antisymm (type_le_mu _ _)
  let o := IsWellOrder.linearOrder (Lt K r)
  let d : @Naming K r Nat o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact (minimum _ _).2 ⟨Nat,o,⟨wellFounded K r⟩,inferInstance,⟨d.witness⟩,rfl⟩

theorem fair_lub (K : Nat) : IsLUB (Set.range fun r => type (Lt K r)) (scale K) := by
  simp_rw [type_eq_mu]
  exact scale_lub K

theorem child_lt (K n : Nat) :
    rho (child (root (K+1)) n) < type (Lt K (n+2)) := by
  rw [type_eq_mu]
  exact child_lt_mu K n

theorem seed_le (K : Nat) : b (K+1) ≤ ⨆ r, type (Lt K r) := by
  rw [(fair_lub K).ciSup_eq]
  exact b_le_scale K

theorem next_band (K r : Nat) :
    epsilonAbove (type (Lt (K+1) r)) < type (Lt (K+1) (r+1)) := by
  rw [type_eq_mu,type_eq_mu]
  exact mu_separation _ _

theorem omega_14_le_oneY : b 2 ≤ type OneY.Numeric.GeneratedLt :=
  (b_le_scale 1).trans_eq Unary.unary_scale

theorem scale_eq_of_seven (K : Nat) (h : ∀ r, Seven K (2*(r+1)+1)) :
    scale K = b (K+1) := by
  refine le_antisymm ((fair_lub K).2 ?_) (b_le_scale K)
  rintro _ ⟨r,rfl⟩
  exact ((address K r).lt_seed (h r)).le

end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.type_eq_mu
#print axioms OmegaY.PTO.Fair.seed_le
#print axioms OmegaY.PTO.Fair.omega_14_le_oneY
#print axioms OmegaY.PTO.Fair.scale_eq_of_seven