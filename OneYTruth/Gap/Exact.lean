import OneYTruth.Gap.ScheduleFormula
import OneYTruth.Gap.NameScheduledEval
import OneYTruth.Gap.ScheduleRead
import OneYTruth.Gap.SetTreeNames
import OneYTruth.Gap.LatePresent
import OneYTruth.Gap.SetTreeInterpret

/-!
# The WO ordinals of the finite thin Gap theories

For a fixed external dimension the value of the upper bound does not
depend on the theorem being proved. The lower comparison uses a shift
of dimension. Neither direction takes a union of the individual theories.
-/
namespace OmegaY.PTO.Gap
open Thin Reduct HeadClock
open HeadClock.OldDef HeadClock.NameEval
attribute [local instance] HeadClock.indexOrder

namespace Thin.HeadClock.NameEval.Schedule

theorem promotes (k : ℕ) : Aux.Script.Promotes (process k) := by
  intro N W D B vl ac hc no L h
  obtain ⟨R,r,u⟩ := h
  have w : Solves R := u
  obtain ⟨S,P,C,e,m,d⟩ := fromTable w.table rfl (same_read r) (child_read r)
  have st : S.stage = Prod.fst := congrArg Names.Table.stage e
  have c : S.child = child R := congrArg Names.Table.child e
  have eq : (fun x y => S.name x = S.name y) = same R := by
    exact (funext fun x => funext fun y => propext (S.eq_name x y)).trans
      (congrArg Names.Table.same e)
  have mem : (fun x y => S.mem (S.name x) (S.name y)) = member R :=
    congrArg Names.Table.member e
  have early := w.early
  have late (i : Index B.H k) (a : Late B.H i) :
      ∃ T, Realizes S i T ∧ SatRead B.H i T ∧
      ∀ z s, S.child s (i,z) ↔ LateChild B.H i T z s := by
    refine ⟨value R i,?_,sat_read r i,?_⟩
    · unfold Realizes
      rw [eq,mem]
      exact w.computes i
    rw [c]
    exact w.late a
  exact ⟨S.Obj,present st m (by rw [c]; exact early) d late vl ac hc no L⟩

end Thin.HeadClock.NameEval.Schedule

namespace Original

theorem comparison_unconditional :
    (∀ i, pto i ≤ b (i+3) ∧ pto i < omegaType) ∧
    (⨆ i, pto i) = omegaType :=
  Aux.Script.comparison_of_processes fun k =>
    ⟨Schedule.process k,Schedule.elementary k,Schedule.promotes k⟩

theorem upper (i : ℕ) : pto i ≤ b (i+3) := (comparison_unconditional.1 i).1
theorem strict_upper (i : ℕ) : pto i < omegaType := (comparison_unconditional.1 i).2
theorem sup_eq_omega : (⨆ i, pto i) = omegaType := comparison_unconditional.2

theorem declared_sup_eq_omega :
    (⨆ i, Declared.pto (Defined.axioms true i)) = omegaType := by
  simpa only [pto_eq] using sup_eq_omega

#print axioms Schedule.promotes
#print axioms upper
#print axioms strict_upper
#print axioms sup_eq_omega
#print axioms declared_sup_eq_omega

end Original
end OmegaY.PTO.Gap
