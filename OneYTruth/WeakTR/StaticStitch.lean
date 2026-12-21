import OneYTruth.WeakTR.StaticResponse

/-! Static relabelling preserves the lower bound, even on a lifted cone. -/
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

variable {μ : Obj A}
theorem joined (k : Answer s F G C u c i D₀) (r : Above F u D₀)
    (m : Shift c u v₀ P₀) (o : IsOrd u) :
    Above (stitch u F G P₀) v₀ D₀ := by
  refine ⟨⟨stitch_def s u r.defn k.defn m.graph,by rw [m.endAt]; exact r.ord,?_⟩,?_⟩
  · intro x y xy yv
    unfold stitch
    by_cases l : mem y u
    · have z : mem x u := o.1 _ l _ xy
      rw [if_pos l,if_pos z]
      exact k.order _ _ xy l
    rw [if_neg l]
    have t := m.hi _ l yv
    split
    · next z => exact (r.toAsc.mono (m.lo _ l yv) t).down (r.toAsc.ordAt t) (k.bound _ z)
    next z => exact r.inc _ _ (m.step _ _ z xy yv) t
  intro x t
  unfold stitch
  split
  · next p => exact k.high _ p
  next p => exact r.high _ (m.hi _ p t)

theorem held (k : Answer s F G C u c i D₀) (v : mem c u) (o : IsOrd u)
    (t : Retains c u P₀ x y) :
    stitch u F G P₀ x = F y := by
  rcases t with ⟨l,rfl⟩|⟨l,rfl⟩
  · have w : mem x u := o.1 _ v _ l
    rw [stitch,if_pos w,k.fixed _ l]
  rw [stitch,if_neg l]

/-- A static charge at each pair. A predicate records exactly which
pairs are in use. -/
def StaticDraw (s : Source.Model true B) (u D₀ : Obj A) (J : Class₂ A)
    (C F : Obj A → Obj A) :=
  Above F u D₀ ∧ ∀ x y, J x y →
    (language s A).edge (C (pair x y)) (F x) (F y)

def Shape (u : Obj A) (J : Class₂ A) :=
  IsOrd u ∧ ∀ x y, J x y → mem x y ∧ Through y u

def Via (J : Class₂ A) (C P₀ : Obj A → Obj A) (c u x y j : Obj A) :=
  (mem y u ∧ J x y ∧ Through j (C (pair x y))) ∨
  (∃ h l, J h l ∧ Retains c u P₀ x h ∧ Retains c u P₀ y l ∧ Through j (C (pair h l))) ∨
  (J x u ∧ Through j (C (pair x u)) ∧ mem j (C (pair c u)) ∧
    (Retains c u P₀ y c ∨ ∃ l, J c l ∧ Retains c u P₀ y l ∧ Through j (C (pair c l))))

#print axioms joined
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
