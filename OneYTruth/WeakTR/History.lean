import OneYTruth.PairPTO.KBOrdinal
import OneYTruth.WeakTR.Limit

/-! The order type of every genuine finite descent tree strictly covers its starting rank. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

open Ordinal
open OneYTruth.WellOrdering (expansion_wellFounded)
namespace History

def tree : KB.Branching Step where
  next := expand
  enabled t _ := t.values ≠ []
  steps := by
    intro a b
    rw [step_iff_nonempty]
    exact ⟨fun ⟨a,i,e⟩ => ⟨i,a,e⟩,fun ⟨i,a,e⟩ => ⟨a,i,e⟩⟩

noncomputable def rank (t : ZeroY.Expr) := (expansion_wellFounded.apply t).rank

theorem step_lt {s t : ZeroY.Expr} (h : Step s t) : rank s < rank t :=
  Acc.rank_lt_of_rel (expansion_wellFounded.apply t) h

theorem descent_lt {s t : ZeroY.Expr} (h : StrictDescent s t) : rank s < rank t := by
  induction h with
  | single h => exact step_lt h
  | tail _ h ih => exact ih.trans (step_lt h)

theorem exact_rank (t : GeneratedExpr) : rank t.val = rho t := by
  induction t using generatedOrder.wf.induction with
  | h t ih =>
    apply le_antisymm
    · unfold rank
      rw [Acc.rank_eq,Ordinal.iSup_le_iff]
      rintro ⟨s,e⟩
      obtain ⟨n,p⟩ := t.property
      let u : GeneratedExpr := ⟨s,n,p.trans (path_of_strictDescent (.single e))⟩
      have lt := (rho_lt_iff u t).mpr (.single e)
      exact Order.succ_le_iff.mpr ((ih u ((typein_lt_typein GeneratedLt).mp lt)).trans_lt lt)
    · apply le_of_forall_lt
      intro o l
      obtain ⟨s,rfl,d⟩ := below_rho l
      exact (ih s ((typein_lt_typein GeneratedLt).mp l)).symm.trans_lt (descent_lt d)

noncomputable def orderType (t : ZeroY.Expr) : Ordinal.{0} :=
  letI := tree.order (expansion_wellFounded.apply t)
  type (tree.before t)

theorem cover (t : GeneratedExpr) : rho t < orderType t.val := by
  rw [← exact_rank]
  exact (tree.bounds (expansion_wellFounded.apply t.val)).1

theorem lower (o : Ordinal.{0}) (h : ∀ m, orderType (term m).val ≤ o) : rho point ≤ o := by
  apply terms_lub.2
  rintro _ ⟨m,rfl⟩
  exact (cover _).le.trans (h m)

#print axioms exact_rank
#print axioms cover
end History

end OneY.WeakTR
