import OneYTruth.WeakTR.DomainChain

/-! Witness closure for any one fixed formula with class parameters, including a counterexample predicate. -/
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

def Reflects (J : Obj A → Obj A → Prop) (b : Obj A) :=
  ∀ x, mem x b → (∃ y, J x y) → ∃ y, mem y b ∧ J x y

theorem hull (d : WRel J) (a : Obj A) :
    ∃ b, SetTree.Closed b ∧ mem a b ∧ Reflects J b := by
  obtain ⟨u,l,k⟩ := SetTree.closed a
  obtain ⟨f,c,z,t⟩ := dep s (J:=Extends J) (extends_def s (J:=J) d) (enlarge s (J:=J) d) u
  have h (i) : SetTree.Closed (f i) := by
    rcases A.pred i with rfl|⟨j,rfl⟩
    · rwa [z]
    exact (t j).1
  have g (i) (y) (p : mem y (f i)) : mem y (f (A.raw.S i)) :=
    (t i).1.trans _ (t i).2.1 _ p
  obtain ⟨b,m⟩ := unionOf s c
  have keep {i y} (p : mem y (f i)) : mem y b := (m _).mpr ⟨_,p⟩
  refine ⟨b,⟨?_,keep (h A.raw.zero).empty,?_⟩,keep (i:=A.raw.zero) (by rwa [z]),?_⟩
  · intro x e y r
    obtain ⟨i,v⟩ := (m _).mp e
    exact keep ((h i).trans _ v _ r)
  · intro x y e r
    obtain ⟨i,p⟩ := (m _).mp e
    obtain ⟨j,q⟩ := (m _).mp r
    obtain ⟨k,v,w⟩ := joint s c g p q
    obtain ⟨u,v,l⟩ := (h k).add _ _ v w
    exact ⟨u,keep v,l⟩
  intro x e r
  obtain ⟨i,p⟩ := (m _).mp e
  obtain ⟨y,q,j⟩ := (t i).2.2 _ p r
  exact ⟨y,keep q,j⟩

omit [Nonempty R] in
/-- For a closed countable domain, the ordinals in it are exactly an initial
segment with no last point. -/
theorem height (h : SetTree.Closed a) :
    ∃ i, SetTree.Build.Ord i ∧ Limit i ∧ ∀ x, mem x i ↔ mem x a ∧ SetTree.Build.Ord x := by
  have d : Wide (fun x : Obj A => SetTree.Build.Ord x) := fun t => Defined.arithmetic s t.ordinal
  obtain ⟨i,k⟩ := Wide.separate s (P:=fun x => SetTree.Build.Ord x) d a
  have p : SetTree.Build.Ord i := by
    refine ⟨?_,fun x t => ((k _).mp t).2.1⟩
    intro x t y u
    obtain ⟨r,o⟩ := (k _).mp t
    exact (k _).mpr ⟨h.trans _ r _ u,member_ord o u⟩
  refine ⟨i,p,?_,k⟩
  rintro ⟨j,t,v⟩
  have r := ((k _).mp t).1
  obtain ⟨u,l,m⟩ := h.add _ _ r r
  have e : u = i := SetTree.ext fun z =>
    (m z).trans (before_mem ⟨t,v⟩ p z).symm
  exact SetTree.irrefl i ((k i).mpr ⟨e ▸ l,p⟩)

#print axioms hull
#print axioms height
end Countable
end Inner

end OneY.WeakTR.Source
