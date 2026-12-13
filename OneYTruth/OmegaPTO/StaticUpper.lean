import OneYTruth.OmegaPTO.StaticRank
import OneYTruth.OmegaPTO.Minimum

/-! Unconditional forward comparison. Each first child only needs
its own countable model. No uniform system of label choices is required. -/
namespace OmegaY.PTO
open Expansion.Dynamics Ordinal

theorem child_lt_mu (K n : Nat) :
    rho (child (root (K+1)) n) < mu K (n+3) := by
  obtain ⟨X,o,w,_,⟨W⟩,e⟩ := (minimum K (n+3)).1
  rw [← e]
  exact W.child_lt

theorem b_le_scale (K : Nat) : b (K+1) ≤ scale K := by
  apply (first_cofinal (root (K+1)) (seed_nonempty _)).2
  rintro _ ⟨n,rfl⟩
  exact (Order.succ_le_iff.mpr (child_lt_mu K n)).trans ((scale_lub K).1 ⟨n+2,rfl⟩)

theorem omegaType_le_scales : omegaType ≤ ⨆ K : Nat, scale K := by
  apply (seeds_cofinal 1).2
  rintro _ ⟨K,rfl⟩
  exact (b_le_scale K).trans (Ordinal.le_iSup _ K)

end OmegaY.PTO

#print axioms OmegaY.PTO.child_lt_mu
#print axioms OmegaY.PTO.b_le_scale
#print axioms OmegaY.PTO.omegaType_le_scales
