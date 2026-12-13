import TBMS.PTO.Tower
import OneYTruth.PairPTO.Epsilon

/-! The limit is the first strict closure point above ω for all countably
infinite presentations. The last-point formula is used for the lower bound. -/
namespace TBMS.PTO
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section

namespace Fair

theorem type_eq (L : Nat → Nat → Prop) [IsWellOrder Nat (Lt L)] :
    type (Lt L) = Order.succ (typein (Lt L) 1) := by
  apply le_antisymm _ (Order.succ_le_iff.mpr (typein_lt_type _ _))
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := typein_surj _ l
  rcases last L x with rfl|p
  · exact Order.lt_succ _
  · exact ((typein_lt_typein _).mpr p).trans (Order.lt_succ _)

end Fair

namespace Tower

theorem exists_gt {a : Ordinal.{0}} (h : a < delta) : ∃ n, a < rank n := by
  by_contra! stop
  exact (not_lt_of_ge (Ordinal.iSup_le_iff.mpr stop)) h

theorem closed (L : Nat → Nat → Prop) [IsWellOrder Nat L] (h : type L < delta) :
    ∃ w : IsWellOrder Nat (Fair.Lt L), @type _ _ w < delta := by
  obtain ⟨n,l⟩ := exists_gt h
  have b : type L ≤ type (rel n) := l.le
  obtain ⟨e⟩ := type_le_iff'.mp b
  letI : IsWellOrder Nat (Fair.Lt (rel n)) := wo (n+1)
  letI w := Fair.ordered ((Fair.witness (rel n)).restrict e)
  exact ⟨w,(Fair.monotone b).trans_lt (below (n+1))⟩

theorem least {d : Ordinal.{0}} (start_lt : ω < d)
    (step : ∀ L : Nat → Nat → Prop, ∀ [_w : IsWellOrder Nat L],
      type L < d → ∃ w' : IsWellOrder Nat (Fair.Lt L), @type _ _ w' < d) : delta ≤ d := by
  have b (n) : rank n < d := by
    induction n with
    | zero => exact start.trans_lt start_lt
    | succ n ih =>
      obtain ⟨w,p⟩ := step (rel n) ih
      exact p
  exact Ordinal.iSup_le_iff.mpr fun i => (b i).le

theorem strict_below_oneY : delta < type OneY.Numeric.GeneratedLt := bound.trans_lt Interval.cap_lt

theorem limit : Order.IsSuccLimit delta := by
  have h := isSuccLimit_opow_left isSuccLimit_omega0 (omega0_pos.trans omega_lt).ne'
  rwa [fixed] at h

theorem epsilon_le (n : Nat) : epsilonAbove (rank n) ≤ delta := epsilonAbove_le (below n) fixed

theorem epsilon_sup : (⨆ n, epsilonAbove (rank n)) = delta := by
  refine le_antisymm (Ordinal.iSup_le_iff.mpr epsilon_le) ?_
  exact Ordinal.iSup_le_iff.mpr fun i => (epsilonAbove_lt (rank i)).le.trans
    (Ordinal.le_iSup (fun n => epsilonAbove (rank n)) i)

end Tower
end
end TBMS.PTO
#print axioms TBMS.PTO.Fair.type_eq
#print axioms TBMS.PTO.Tower.closed
#print axioms TBMS.PTO.Tower.least
#print axioms TBMS.PTO.Tower.epsilon_sup
