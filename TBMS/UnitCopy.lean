import TBMS.Bands
import ZeroY.Structural.DepthExpansion
import ZeroY.Structural.RawRecognition

/-! Transport the previously verified BMS parent-depth preservation theorem
to arbitrary finite partitions of ordinal-labelled TBMS rows. -/
namespace TBMS.Bands

open YesMetaZFC.BMS

theorem unit_iff_depthRegular (a : BMSArray) : (∀ j, UnitRow a j) ↔ ZeroY.DepthRegular a := by
  constructor
  · intro all j i _
    have h := all j i
    cases p : parent j a i <;>
      simpa only [p, value, ZeroY.matrixEntry_eq_entry_getD, Option.elim] using h
  · intro reg j i
    by_cases hi : i < a.length
    · have h := reg j i hi
      cases p : parent j a i <;>
        simpa only [p, value, ZeroY.matrixEntry_eq_entry_getD, Option.elim] using h
    · have out : a[i]? = none := List.getElem?_eq_none (by omega)
      have nop : parent j a i = none := by
        cases p : parent j a i with
        | none => rfl
        | some k => exact (hi (parent_some_target_valid p)).elim
      simp [value,entry?,out,nop]

theorem unit_expand (a : ValidArray) (unit : ∀ j, UnitRow a.raw j) (n : Nat) :
    ∀ j, UnitRow (a.expand n).raw j := (unit_iff_depthRegular _).mpr
  (ZeroY.BMS.depthRegular_expand ((unit_iff_depthRegular _).mp unit) n)

theorem unit_trim_iff (a : BMSArray) :
    (∀ j, UnitRow (trimZeroRows a) j) ↔ ∀ j, UnitRow a j := by
  rw [unit_iff_depthRegular,unit_iff_depthRegular,ZeroY.depthRegular_trimZeroRows_iff]

theorem unit_expandRaw (a : ValidArray) (unit : ∀ j, UnitRow a.raw j) (n : Nat) :
    ∀ j, UnitRow (expandRaw a.raw n) j :=
  (unit_trim_iff _).mp (unit_expand a unit n)

end TBMS.Bands
