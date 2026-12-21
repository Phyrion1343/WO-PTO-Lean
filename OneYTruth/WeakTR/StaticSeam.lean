import OneYTruth.WeakTR.StaticReady

/-! Lower the terminal charge once, leaving every internal charge unchanged. This also treats the seam whose source is the paying column itself. -/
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

noncomputable def replaceOne (C : Obj A → Obj A) (c u i : Obj A) (x : Obj A) :=
  if x = pair c u then i else C x

omit [Nonempty N] [Nonempty R] in
theorem replacement (p : MapDef C) (l : Through i (C (pair c u))) :
    Bill C (replaceOne C c u i) u ∧ replaceOne C c u i (pair c u) = i := by
  refine ⟨⟨?_,?_,?_⟩,if_pos rfl⟩
  · intro X Γ x y a b
    have t := Defined.arithmetic s (a.eq (Expr.const _ (pair c u)))
    refine ((t.and (Defined.arithmetic s ((Expr.const _ i).eq b))).or (t.neg.and (p a b))).congr ?_
    intro j
    by_cases z : x j = pair c u <;> simp [replaceOne,z]
  · intro x _
    unfold replaceOne
    split
    · next h => rw [h]; exact l
    exact .inr rfl
  intro x y _ r
  exact if_neg (fun (e : pair x y = pair c u) => SetTree.irrefl u ((pair_split e).2 ▸ r))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Recover.owner (p : J c u) (t : Retains c u P₀ y c)
    (r : mem i (C (pair c u))) (w : Through j i) :
    Recover J C P₀ (replaceOne C c u i) c u c y j := by
  refine .inr (.inr ⟨p,?_,?_,.inl t⟩) <;> simp only [replaceOne]
  · exact w
  exact r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Recover.other (v : x ≠ c) (b : Via J C P₀ c u x y j)
    (m : mem (C (pair x u)) (C (pair c u))) :
    Recover J C P₀ (replaceOne C c u i) c u x y j := by
  rcases b with l|r|⟨h,t,_,q⟩
  · exact .inl l
  · exact .inr (.inl r)
  have e : replaceOne C c u i (pair x u) = C (pair x u) :=
    if_neg fun w => v (pair_split w).1
  exact .inr (.inr ⟨h,e.symm ▸ t,e.symm ▸ m,q⟩)

#print axioms replacement
#print axioms Recover.owner
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
