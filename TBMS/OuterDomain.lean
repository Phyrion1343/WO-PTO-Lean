import TBMS.GridSupport
import TBMS.NativeClosure
import TBMS.ProfileOrder
import TBMS.UnitCopy
import ZeroY.Seed

/-! Conditions on one source. The parent-depth predicate refers to the
sampled native profiles on the actual ordinal endpoint grid. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

noncomputable section

def matrixOf (M : HeightModel) (x : Expr) := bandMatrix M (starts (endpoints M x)) x.columns

structure OuterDomain (M : HeightModel) (x : Expr) : Prop where
  regular : x.Regular
  storage : ∀ c ∈ x.columns, StoredColumn M c.entries
  unit : ∀ j, UnitRow (matrixOf M x) j

theorem singleHeight_grid (M : HeightModel) {h : Expr} (hp : M.height h ≠ 0) :
    endpoints M (liftHeight h) = {M.height h} := by
  ext a
  simp [endpoints, liftHeight, one, Expr.columns, Column.entries, columnVerticals, verticalAdd,
    wordHeight]
  exact fun eqn => eqn ▸ hp

private theorem starts_singleton (o : Ordinal) : starts {o} = [0] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have iz : i = 0 := by simpa using hi
  subst i
  simp [starts]

theorem singleHeight_matrix (M : HeightModel) {h : Expr} (hp : 0 < M.height h) :
    matrixOf M (liftHeight h) = [[0],[1]] := by
  rw [matrixOf, singleHeight_grid M hp.ne',starts_singleton]
  simp only [bandMatrix,liftHeight,one,Expr.columns,List.nil_append,List.cons_append,
    List.map_cons,List.map_nil,sampled,Column.entries]
  change [[0],[if 0 < M.height h then 1 else 0]] = _
  rw [if_pos hp]

private theorem singleton_unit (j : Nat) : UnitRow [[0],[1]] j :=
  (unit_iff_depthRegular _).mpr (ZeroY.seed_structural 1).1 j

theorem liftHeight_mem (M : HeightModel) (adm : Admissible M) {h : Expr} (hm : M.admits h)
    (regular : h.Regular) : OuterDomain M (liftHeight h) where
  regular := by
    exact ⟨⟨trivial,fun _ => rfl,trivial⟩,(fun e => nomatch e),⟨trivial,Nat.zero_lt_one,regular⟩⟩
  storage := by
    intro c hc
    simp [liftHeight,one,Expr.columns] at hc
    rcases hc with rfl | rfl
    · exact ⟨by simp [Admitted,Column.entries],by simp [Column.entries],by simp [Column.entries]⟩
    · exact ⟨by simpa [Admitted,Column.entries] using hm,by simp [Column.entries],by simp [Column.entries]⟩
  unit := by rw [singleHeight_matrix M (adm.positive h hm)]; exact singleton_unit

end
end TBMS.Geometry

