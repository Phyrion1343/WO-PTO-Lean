import TBMS.PTO.Ceiling
import TBMS.PTO.FairGrowth
import TBMS.PTO.TowerBase

namespace TBMS.PTO.Tower
open Ordinal
open scoped Ordinal
noncomputable section

theorem capped (n : Nat) :
    ∃ w : IsWellOrder Nat (rel n), @Ordinal.type _ _ w < Interval.cap := by
  induction n with
  | zero =>
    refine ⟨inferInstanceAs (IsWellOrder Nat (· < ·)),?_⟩
    exact type_nat_lt.trans_lt Interval.omega_lt
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    letI := w
    exact Interval.below (rel n) h

instance wo (n : Nat) : IsWellOrder Nat (rel n) := (capped n).choose

def rank (n : Nat) := type (rel n)
def delta := ⨆ n, rank n

theorem start : rank 0 = ω := type_nat_lt

theorem rank_lt (n : Nat) : rank n < Interval.cap := (capped n).choose_spec

theorem bound : delta ≤ Interval.cap :=
  Ordinal.iSup_le_iff.mpr fun i => (rank_lt i).le

theorem increasing : StrictMono rank := by
  apply strictMono_nat_of_lt_succ
  intro n
  letI : IsWellOrder Nat (Fair.Lt (rel n)) := wo (n+1)
  exact Fair.growth (rel n)

theorem below (n : Nat) : rank n < delta :=
  (increasing (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup rank _)

theorem omega_lt : ω < delta := start.symm.trans_lt (below _)

theorem fixed : ω ^ delta = delta := by
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  have e : ω ^ delta = ⨆ n, ω ^ rank n := (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small
  rw [e,Ordinal.iSup_le_iff]
  intro n
  letI : IsWellOrder Nat (Fair.Lt (rel (n+1))) := wo (n+2)
  let W := Fair.witness (rel (n+1))
  exact (W.bound (a:=rank n) (increasing (Nat.lt_succ_self n))).trans
    ((typein_lt_type _ _).le.trans (below (n+2)).le)

end
end TBMS.PTO.Tower
#print axioms TBMS.PTO.Tower.fixed
#print axioms TBMS.PTO.Tower.below
