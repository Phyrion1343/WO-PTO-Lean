import OneYTruth.WeakTR.MinChoice

/-! The minimal bad successor relation is low, so one can use it through arbitrary internal stages. -/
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

omit s in
theorem count_test (m : ℕ) (b : Term Γ.num n) (c : Term Γ.num o) :
    Defined B Γ (fun t => B.test lessIndex ((countNo h m).app (n t)) ((countNo h m).app (o t))) := by
  have p : Defined B Γ (fun t => ∃ i, (countNo h m).app (n t) = i ∧
      ∃ j, (countNo h m).app (o t) = j ∧ B.test lessIndex i j) := by
    refine Defined.exN ?_
    intro Y Δ π d i e
    refine ((countNo h m).defines (d.num b) e).and (Defined.exN ?_)
    intro Z Θ ρ f j g
    exact ((countNo h m).defines (f.num (d.num c)) g).and (Defined.test _ (f.num e) g)
  exact p.congr (fun _ => by simp)

theorem minimal_def (m : ℕ) (k : Shown B Γ p) (v : Term Γ.num n) :
    Defined B Γ (fun u => Minimal A h m (p u) (n u)) := by
  refine (branch_def s m k v).and (Defined.allN ?_)
  intro Y Δ π d i e
  exact (branch_def s m (k.comp (d.ground B)) e).imp (count_test h m e (d.num v)).neg

def LeastStep (A : Numbers B) (h : ModelOf numberTruth B.test B.sets)
    (m : ℕ) (x y : Obj A) :=
  ∃ i, num A i = y ∧ Minimal A h m x i

theorem least_def (A : Numbers B) (m : ℕ) : WRel (LeastStep A h m) := by
  intro X Γ x y a b
  refine Defined.exN ?_
  intro Y Δ π d i e
  exact (Defined.arithmetic s ((Expr.num A e).eq (b.comp (d.ground B)))).and
    (minimal_def s h m (a.comp (d.ground B)) e)

theorem least_bad (k : Bad (HistoryMove A m) x) :
    Bad (LeastStep A h m) x := by
  refine bad_of_persists s (J:=LeastStep A h m) (S:=Bad (HistoryMove A m))
    (least_def s h A m) (Bad.wide s (J:=HistoryMove A m) (history_def s A m)) ?_ k
  intro v p
  obtain ⟨i,b⟩ := minimal_child s h p
  exact ⟨_,⟨i,rfl,b⟩,b.1.2⟩

#print axioms least_bad
end Play
end Countable
end Inner

end OneY.WeakTR.Source
