import OneYTruth.WeakTR.FrameAdvance

/-! Cold steps of the actual interpreted expansion program strictly reduce the last label. Induction over the number of insertions uses only a low predicate. -/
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

theorem all_due (m : ℕ) (i l k c : N) (v : (widthNo H₀ m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) (r : Rate s H₀ m i w) :
    ∀ n, Due s H₀ m i n w := by
  let P (n : N) := Due s H₀ m i n w
  have g : Defined B (one N R O) P := by
    have t : Term (one N R O).num id := .inl rfl
    exact due_def s H₀ m (plain s (Term.const i)) (plain s t) (.const _ w)
  refine numInd s A (p:=P) g ?_ (fun n => due_step s H₀ m i l k c n v e)
  obtain ⟨F,t,rfl⟩ := restore s (actual_shape H₀ A m i) r
  have u : A.raw.S ((stopNo H₀ m).eval A i A.raw.zero) = (widthNo H₀ m).app i :=
    (congrArg _ (frame_zero H₀ A m i l k c i i i v e).1).trans v.symm
  change Due s H₀ m i A.raw.zero _
  unfold Due
  rw [← u]
  refine save s (virtual_shape H₀ m i l k c _ v e) (F:=F) ⟨u.symm ▸ t.1,?_⟩
  rintro _ _ _ ⟨j,x,y,rfl,rfl,rfl,b,h⟩
  rw [u] at b
  have p := (frame_zero H₀ A m i l k c j y x v e).2 (v ▸ b) h
  exact t.2 _ _ _ ⟨j,x,y,rfl,rfl,rfl,b,p⟩

theorem cold_decrease (m : ℕ) (i z l k c : N) (step : B.test (stepIndex m) i z)
    (v : (widthNo H₀ m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) (r : Rate s H₀ m i w) :
    ∃ y, Rate s H₀ m z y ∧ mem y w := by
  let n := (countNo H₀ m).app z
  have u := (frame_final H₀ A m i l k c z i i i v e step).1
  refine trim s (virtual_shape H₀ m i l k c n v e) (actual_shape H₀ A m z) ?_ ?_
    (all_due s H₀ m i l k c v e r n)
  · unfold n
    rw [u]
    exact (SetTree.successor _ _ _).mpr (.inr rfl)
  rintro _ _ _ ⟨j,x,y,rfl,rfl,rfl,b,h⟩
  have p := (frame_final H₀ A m i l k c z j y x v e step).2 b h
  refine ⟨j,x,y,rfl,rfl,rfl,?_,p⟩
  unfold n
  rw [u]
  exact (SetTree.lt_num _ _ _).mp ((SetTree.successor _ _ _).mpr
    (.inl ((SetTree.lt_num _ _ _).mpr b)))

theorem drop_decrease (m : ℕ) (i z : N) (step : B.test (stepIndex m) i z)
    (v : (widthNo H₀ m).app i = A.raw.S ((widthNo H₀ m).app z))
    (r : Rate s H₀ m i w) : ∃ y, Rate s H₀ m z y ∧ mem y w := by
  refine trim s (actual_shape H₀ A m i) (actual_shape H₀ A m z) ?_ ?_ r
  · rw [v]
    exact (SetTree.successor _ _ _).mpr (.inr rfl)
  rintro _ _ _ ⟨j,x,y,rfl,rfl,rfl,b,h⟩
  refine ⟨j,x,y,rfl,rfl,rfl,?_,prefix_parent H₀ A m i z j y x step b v h⟩
  rw [v]
  exact (SetTree.lt_num _ _ _).mp ((SetTree.successor _ _ _).mpr
    (.inl ((SetTree.lt_num _ _ _).mpr b)))

#print axioms cold_decrease
#print axioms drop_decrease

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
