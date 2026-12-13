import TBMS.PTO.FairDescent
import TBMS.PTO.Ranks

/-! The finite offset in the physical heights is absorbed by every
infinite level order. Only the fair iterates are needed. -/
namespace TBMS.PTO.Fair
open Native Bands Ordinal
open scoped Ordinal
noncomputable section

theorem enough {a : Ordinal.{0}} (h : a < tbmsType) (l : ω ≤ a) :
    ∃ k, 2 + a < stage k := by
  have e : 2 + a = a := by simpa using natCast_add_of_omega0_le l 2
  rw [e]
  rw [tbmsType_eq] at h
  exact Ordinal.lt_iSup_iff.mp h

theorem lower (step : ∀ (k : Nat) (L : Nat → Nat → Prop) [_w : IsWellOrder Nat L],
    2 + type L < stage k → Nonempty (Simulation L (Native.tower (k+1)))) :
    Tower.delta ≤ tbmsType := by
  have b (n : Nat) : Tower.rank n < tbmsType := by
    induction n with
    | zero => exact Tower.start.trans_lt (stage_one.symm.trans_lt (stage_lt _))
    | succ n ih =>
      have l : ω ≤ Tower.rank n := Tower.start.ge.trans (Tower.increasing.monotone (Nat.zero_le n))
      obtain ⟨k,p⟩ := enough ih l
      obtain ⟨S⟩ := step k (Tower.rel n) p
      letI : IsWellOrder Nat (Lt (Tower.rel n)) := Tower.wo (n+1)
      exact (S.lower (native_stage_order (k+1)).accessible).trans_lt (stage_lt (k+1))
  exact Ordinal.iSup_le_iff.mpr fun i => (b i).le

end
end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.lower
