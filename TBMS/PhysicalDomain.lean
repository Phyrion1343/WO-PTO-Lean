import TBMS.OuterDomain
import TBMS.TerminalGeometry
import TBMS.NativeParentAgreement
import TBMS.NativeIsolation

/-! Accessibility on one admissible height system requires the unit
parent-depth equations and admitted heights. Canonical ordering of the
entries is an additional invariant for literal syntactic comparison. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

noncomputable section

structure PhysicalDomain (M : HeightModel) (x : Expr) : Prop where
  regular : x.Regular
  admitted : ∀ c ∈ x.columns, Admitted M c.entries
  unit : ∀ j, UnitRow (matrixOf M x) j

theorem OuterDomain.physical {M : HeightModel} {x : Expr} (h : OuterDomain M x) : PhysicalDomain M x :=
  ⟨h.regular,fun c hc => (h.storage c hc).admitted,h.unit⟩

theorem PhysicalDomain.agreement {M : HeightModel} (adm : Admissible M) {x : Expr}
    (h : PhysicalDomain M x) : EntryAgreement M adm x :=
  entryAgreement_of_unit M adm x h.regular.positive
    (fun nonempty => h.regular.initial_zero (fun eqn => nonempty (eqn ▸ rfl))) h.admitted h.unit

theorem PhysicalDomain.delete {M : HeightModel} {p : Expr} (h : PhysicalDomain M (p.snoc .nil)) :
    PhysicalDomain M p := by
  refine ⟨h.regular.1,fun c hc => h.admitted c (List.mem_append_left _ hc),?_⟩
  have eqn : (matrixOf M (p.snoc .nil)).take p.columns.length = matrixOf M p := by
    simp [matrixOf,endpoints_snoc_zero,bandMatrix,Expr.columns]
  rw [← eqn,unit_iff_depthRegular]
  exact ZeroY.depthRegular_take ((unit_iff_depthRegular _).mp h.unit) _

end
end TBMS.Geometry
