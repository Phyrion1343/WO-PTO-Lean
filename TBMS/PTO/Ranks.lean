import TBMS.WellOrdering

namespace TBMS.PTO
open Bands Native Geometry Relation Ordinal
noncomputable section

def Before (x y : StandardExpr) := ExprLt x.val y.val
instance ordered : IsWellOrder StandardExpr Before := standard_wellOrder

def tbmsType := type Before
def stage (n : Nat) := (native_stage_order n).accessible.rank

theorem standard_rank (x : StandardExpr) (a : Acc FiniteStep x.val) :
    a.rank = typein Before x := by
  induction x using ordered.wf.induction with
  | h x ih =>
    apply le_antisymm
    · rw [Acc.rank_eq,Ordinal.iSup_le_iff]
      intro y
      obtain ⟨k,hk⟩ := standard_iff_tower_path.mp x.property
      let t : StandardExpr := ⟨y.val,standard_iff_tower_path.mpr ⟨k,hk.head y.property⟩⟩
      have l : Before t x := (standard_comparison_iff_reachable _ _).mpr (.single y.property)
      exact Order.succ_le_of_lt ((ih t l (a.inv y.property)).trans_lt
        ((typein_lt_typein Before).mpr l))
    · apply le_of_forall_lt
      intro b l
      obtain ⟨y,rfl⟩ := typein_surj Before (l.trans (typein_lt_type _ _))
      have p := (typein_lt_typein Before).mp l
      have e := (standard_comparison_iff_reachable y x).mp p
      exact (ih y p (a.inv_of_transGen e)).symm.trans_lt (rank_lt_of_path a e)

theorem stage_lt (n : Nat) : stage n < tbmsType :=
  (standard_rank ⟨tower n,standard_iff_tower_path.mpr ⟨n,.refl⟩⟩
    (native_stage_order n).accessible).trans_lt (typein_lt_type Before _)

theorem stage_mono : StrictMono stage :=
  strictMono_nat_of_lt_succ fun n => (native_stage_order (n+1)).accessible.rank_lt_of_rel
    (tower_zero_edge n)

theorem stage_one : stage 1 = ω := rank_tower_one _
theorem stage_zero : stage 0 = 1 := rank_one (native_stage_order 0).accessible

theorem tbmsType_eq : tbmsType = ⨆ n, stage n := by
  apply le_antisymm _ (Ordinal.iSup_le_iff.mpr fun n => (stage_lt n).le)
  apply le_of_forall_lt
  intro b l
  obtain ⟨x,rfl⟩ := typein_surj Before l
  obtain ⟨k,hk⟩ := standard_iff_tower_path.mp x.property
  have p := TransGen.tail' hk (tower_zero_edge k)
  have a := (native_stage_order (k+1)).accessible
  exact ((standard_rank x (a.inv_of_transGen p)).symm.trans_lt
    (rank_lt_of_path a p)).trans_le (Ordinal.le_iSup stage (k+1))

theorem carrier (k : Nat) :
    ∃ M : HeightModel, Admissible M ∧ M.admits (tower k) ∧ M.height (tower k) = stage k := by
  suffices ∃ M : HeightModel, Admissible M ∧ M.admits (tower k) by
    obtain ⟨M,h,m⟩ := this
    exact ⟨M,h,m,h.faithful _ m⟩
  induction k with
  | zero => exact ⟨_,oneRow_admissible,oneRow_admissible.one_mem⟩
  | succ k ih =>
    obtain ⟨M,h,m⟩ := ih
    have root := root_of_lift h m (tower_regular k) (native_copyStorage h)
    exact ⟨_,nextRow_admissible root,.refl,root.rootSingle⟩

end
end TBMS.PTO
#print axioms TBMS.PTO.tbmsType_eq
