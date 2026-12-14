import OneYTruth.Gap.EarlyOut
import OneYTruth.Gap.OldSize

/-! The early symbol tests are single old-carrier formulas in every
head, whether or not it satisfies V=L. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef
open Reduct Function
variable {X : Base → Type} {Γ : Ctx X} {i : Arr X Ord} {a x : Var X}

theorem Def.earlyRun (l : Term Γ (fun B z => ordObj B (i B z))) (w : Term Γ a) :
    Def Γ (fun B z => ∃ d t, HullCatalog.Run B.H (i B z) (a B z) d t) := by
  refine ⟨_,earlyCode_matrix,fun n => if n = 3 then fun B z => ordObj B (i B z) else a,?_,?_⟩
  · intro n _; dsimp only; split <;> assumption
  exact fun B z => earlyRun_real B.H (i := i B z) rfl

theorem Def.earlyNextRun (l : Term Γ (fun B z => ordObj B (i B z))) (w : Term Γ a) :
    Def Γ (fun B z => ∃ d t, HullCatalog.Run B.H (next B.H (i B z)) (a B z) d t) := by
  refine ⟨_,earlyNextCode_matrix,fun n => if n = 8 then fun B z => ordObj B (i B z) else a,?_,?_⟩
  · intro n _; dsimp only; split <;> assumption
  exact fun B z => earlyNextRun_real B.H (i := i B z) rfl

theorem Def.earlyGood (l : Term Γ (fun B z => ordObj B (i B z))) (w : Term Γ x) :
    Def Γ (fun B z => EarlyGood B.H (i B z) (x B z)) := by
  apply exObj
  intro Y Δ π m v e
  exact ((earlyNextRun (i := fun B z => i B (π B z)) (m l) e).and
    (mem (m w) e)).congr fun _ _ =>
      ⟨fun ⟨⟨d,t,h⟩,n⟩ => ⟨d,t,h,n⟩,fun ⟨d,t,h,n⟩ => ⟨⟨d,t,h⟩,n⟩⟩

theorem earlyOut_graph (l : Term Γ (fun B z => ordObj B (i B z))) (w : Term Γ x) :
    GraphOf Γ (fun B z => EarlyOut B.H (i B z) (x B z)) := by
  have p := (Def.earlyGood l w).fst
  refine ((p.and w.graph).or (p.neg.and (zero_graph Γ))).congr fun B z => ?_
  by_cases h : EarlyGood B.H (i B z.1) (x B z.1) <;> simp [EarlyOut,h]

#print axioms earlyOut_graph
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef
