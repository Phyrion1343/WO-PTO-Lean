import OneYTruth.WeakTR.NumericRows

/-! The actual and virtual costs are low predicates of a history index, a copy number and an ordinal. -/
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

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

namespace Rows

open Script.Internal
variable (H₀ : ModelOf numberTruth B.test B.sets)
variable {n₁ n₂ n₃ n₄ : X → N} {m : ℕ}
set_option maxHeartbeats 1400000

theorem actual_def (A : Numbers B) (m : ℕ) (d : Known B Γ n) :
    Triples B Γ (fun z => actual A H₀ m (n z)) := by
  refine plot_def s A (d.apply (widthNo H₀ m)) (E:=fun z => Parent A m (n z)) ?_
  intro Y Δ π i y x v r j k
  exact ((d.comp v).pair A r).test (j.pair A k) _

theorem virtual_def (A : Numbers B) (m : ℕ) (d : Known B Γ n) (b : Known B Γ o) :
    Triples B Γ (fun z => virtual A H₀ m (n z) (o z)) := by
  refine plot_def s A (((d.pair A b).apply (stopNo H₀ m).value).succ A)
    (E:=fun z => Leg A m (n z) (o z)) ?_
  intro Y Δ π i y x v r j k
  exact ((d.comp v).pair A ((b.comp v).pair A r)).test (j.pair A k) _

def Rate (s : Source.Model true B) (h : ModelOf numberTruth B.test B.sets)
    (m : ℕ) (i : N) (w : Obj A) :=
  Cost s (actual A h m i) (num A ((widthNo h m).app i)) w

def Due (s : Source.Model true B) (h : ModelOf numberTruth B.test B.sets)
    (m : ℕ) (i n : N) (w : Obj A) :=
  Cost s (virtual A h m i n) (num A (A.raw.S ((stopNo h m).eval A i n))) w

theorem rate_def (m : ℕ) (d : Known B Γ n) (t : Shown B Γ p) :
    Defined B Γ (fun z => Rate s H₀ m (n z) (p z)) := by
  refine (d.apply (widthNo H₀ m)).use (P:=fun z j =>
    Cost s (actual A H₀ m (n z)) (num A j) (p z)) ?_
  intro Y Δ π i g h
  exact cost_def s ((actual_def s H₀ A m d).comp g) (Expr.num A h) (t.comp (g.ground B))

theorem due_def (m : ℕ) (d : Known B Γ n) (b : Known B Γ o) (t : Shown B Γ p) :
    Defined B Γ (fun z => Due s H₀ m (n z) (o z) (p z)) := by
  refine (((d.pair A b).apply (stopNo H₀ m).value).succ A).use (P:=fun z j =>
    Cost s (virtual A H₀ m (n z) (o z)) (num A j) (p z)) ?_
  intro Y Δ π i g h
  exact cost_def s ((virtual_def s H₀ A m d b).comp g) (Expr.num A h) (t.comp (g.ground B))

section
omit s [Nonempty R] [Nonempty O]
theorem actual_shape (A : Numbers B) (m : ℕ) (i : N) :
    DiagramAt (num A ((widthNo H₀ m).app i)) (actual A H₀ m i) :=
  plot_shape H₀ _ _ (visible_bound H₀ A m i)

theorem virtual_shape (m : ℕ) (i l k c n : N) (v : (widthNo H₀ m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) :
    DiagramAt (num A (A.raw.S ((stopNo H₀ m).eval A i n))) (virtual A H₀ m i n) :=
  plot_shape H₀ _ _ (fun r y x => frame_bounds H₀ A m i l k c n r y x v e)
end

#print axioms rate_def
#print axioms due_def
#print axioms virtual_shape

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
