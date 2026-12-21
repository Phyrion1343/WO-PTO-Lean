import OneYTruth.WeakTR.SplitShield
import OneYTruth.WeakTR.HotCriterion
import OneYTruth.WeakTR.BudgetCollision

/-! Select the least copy count that admits a bad successor, using the model's own notion of an infinite path. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

open Script.Internal
variable (h : ModelOf numberTruth B.test B.sets) {m : ℕ}

def Branch (A : Numbers B) (m : ℕ) (x : Obj A) (i : N) :=
  HistoryMove A m x (num A i) ∧ Bad (HistoryMove A m) (num A i)

theorem branch_def (m : ℕ) (k : Shown B Γ p) (v : Term Γ.num n) :
    Defined B Γ (fun u => Branch A m (p u) (n u)) :=
  (history_def s A m k (Expr.num A v)).and
    (Bad.wide s (J:=HistoryMove A m) (history_def s A m) (Expr.num A v))

def Minimal (A : Numbers B) (h : ModelOf numberTruth B.test B.sets)
    (m : ℕ) (x : Obj A) (i : N) :=
  Branch A m x i ∧
    ∀ j, Branch A m x j → ¬B.test lessIndex ((countNo h m).app j) ((countNo h m).app i)

theorem minimal_child (k : Bad (HistoryMove A m) x) :
    ∃ i, Minimal A h m x i := by
  let P (w : Obj A) := ∃ i, Branch A m x i ∧ ∃ j, (countNo h m).app i = j ∧ num A j = w
  have p : Wide P := by
    intro X Γ w t
    refine Defined.exN ?_
    intro Y Δ π d i e
    refine (branch_def s m (.const _ x) e).and (Defined.exN ?_)
    intro Z Θ ρ f j g
    exact ((countNo h m).defines (f.num e) g).and
      (Defined.arithmetic s ((Expr.num A g).eq (t.comp ((d.trans f).ground B))))
  obtain ⟨y,⟨a,b,rfl,rfl,t⟩,u⟩ := k.move s
  have q : Branch A m (num A a) b := ⟨(history_eq A m _ _).mpr t,u⟩
  obtain ⟨w,_,⟨i,z,j,rfl,rfl⟩,v⟩ := Wide.minimal s (P:=P) p
    ⟨_,Local.Diagram.numeral_ord A ((countNo h m).app b),b,q,_,rfl,rfl⟩
  exact ⟨i,z,fun l e r => v _ ((SetTree.lt_num _ _ _).mpr r) ⟨l,e,_,rfl,rfl⟩⟩

#print axioms minimal_child
end Play
end Countable
end Inner

end OneY.WeakTR.Source
