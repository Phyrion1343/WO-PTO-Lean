import OneYTruth.WeakTR.SpacingBounds

/-! Absorption for one inserted lower ticket, with equality of the old upper boundary. The bottom spacing is exactly one ordinal successor. -/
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

variable
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Spacing
variable {D T U' : Obj A} {op : Class₂ A}

variable {I : Obj A} (c : Scale T op) {v₁ v₂ : Obj A}

theorem Next.unique (u : Next op i x y) (v : Next op i x z) : y = z := by
  rcases SetTree.Build.compare _ _ u.1 v.1 with k|k|k
  · exact (v.2.2.2 _ k u.2.1 u.2.2.1).elim
  · exact k
  exact (u.2.2.2 _ k v.2.1 v.2.2.1).elim

theorem Next.absorb (u : Next op i x z) (h : mem x y) (l : mem y z) :
    Next op i y z := by
  refine ⟨u.1,l,u.2.2.1,?_⟩
  intro v k m
  exact u.2.2.2 _ k ((member_ord u.1 k).1 _ m _ h)

theorem Next.inside (u : Next op i x z) (a : mem j i) (h : mem y z)
    (v : Next op j y b) (e : ∀ t, op j (pair y t) → Next op j y t) :
    mem b z := by
  obtain ⟨t,l,g⟩ := u.2.2.1 j a y h
  exact (e t g).unique v ▸ l

theorem Next.unit (x₀ : IsOrd x) (u : Next op (num A A.raw.zero) x y) :
    Levels.Before (SetTree.V A) x y := by
  obtain ⟨z,p,h⟩ := ordinal_next x₀
  rcases SetTree.Build.compare _ _ p u.1 with l|l|l
  · exact (u.2.2.2 _ l h.1 (fun _ e => (SetTree.zero A _ e).elim)).elim
  · exact l ▸ h
  rcases h.2 _ l with m|rfl
  · exact (SetTree.irrefl y (u.1.1 _ u.2.1 _ m)).elim
  exact (SetTree.irrefl _ u.2.1).elim

include c
theorem absorb (p : mem i T) (q : mem j i)
    (u : op i (pair x z)) (v : op j (pair x y)) :
    mem y z ∧ op i (pair y z) := by
  have h := (c.eq _ p _ _).mp u
  have l := c.ord.1 _ p _ q
  have b := (c.eq _ l _ _).mp v
  have k := h.inside q h.2.1 b (fun _ => (c.eq _ l _ _).mp)
  exact ⟨k,(c.eq _ p _ _).mpr (h.absorb b.2.1 k)⟩

#print axioms absorb
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
