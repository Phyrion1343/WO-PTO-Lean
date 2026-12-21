import OneYTruth.WeakTR.Simultaneous

/-! Reflection on a numerical initial segment, including the maximum point of the input. -/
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

theorem numeral_param (A : Numbers B) (c : Obj A) (n : N) : Param c (num A n) := by
  refine numInd s A (p:=fun n => Param c (num A n)) ?_ (Param.zero c) ?_ n
  · exact param_def s (.const _ c) (Expr.num A (show Term (one N R O).num id from .inl rfl))
  intro i h b k l
  have m := h b k l
  obtain ⟨z,p,q⟩ := k.add _ _ m m
  have e : z = num A (A.raw.S i) :=
    SetTree.ext fun t => (q t).trans (SetTree.successor A i t).symm
  exact e ▸ p

theorem numbered (A : Numbers B) (c : Obj A) (n : N) : Available c (num A n) := by
  intro x h
  obtain ⟨i,rfl⟩ := (numbers A x).mp ((omega_ord A).1 _ (full A n) _ h)
  exact numeral_param s A c i

def Rising (F : Obj A → Obj A) (u : Obj A) :=
  ∀ x y, mem x y → (mem y u ∨ y = u) → mem (F x) (F y)

theorem cut (n : N) (p : MapDef F) (u₀ : u = num A (A.raw.S n))
    (r : Rising F u) (o : IsOrd (F u)) (v : (language s A).edge (F b) (F c) (F u)) :
    ∃ G, Reply s u (F b) (F c) (F u) F G := by
  subst u
  have z := (SetTree.successor A n (num A n)).mpr (.inr rfl)
  refine simultaneous s o (r _ _ z (.inr rfl)) v (Grid.interval s A _)
    (numeral_param s A _ _) (numbered s A _ _) p ?_
  intro x m
  rcases (SetTree.successor A n x).mp m with t|rfl
  · exact .inl (r _ _ t (.inl z))
  exact .inr rfl

#print axioms cut
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
