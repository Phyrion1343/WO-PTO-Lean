import OneYTruth.WeakTR.PortProduct

/-! Ordinal names for history marks. The image of (0,λ) literally equals λ, even in the presence of limit marks. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

structure ProductScale (a b g t : Obj A) : Prop where
  ord : IsOrd t
  total : ∀ i j, mem i a → mem j b → ∃ v, lookup g (pair i j) v
  bound : ∀ i j v, lookup g (pair i j) v → mem v t
  single : ∀ i j v w, lookup g (pair i j) v → lookup g (pair i j) w → v = w
  less : ∀ i j k e v w, lookup g (pair i j) v → lookup g (pair k e) w →
    (mem v w ↔ lowers k e i j)
  initial : ∀ j, mem j b → lookup g (pair (zero A) j) j

theorem product_scale (o : IsOrd a) (u : IsOrd b) (l : mem (zero A) a) :
    ∃ g t, ProductScale a b g t := by
  obtain ⟨d,h⟩ := rows s a b
  have r := ordered_product s o u h
  obtain ⟨g,t,p⟩ := r.positions s
  have q (i j) (v : mem i a) (w : mem j b) := p.at_point ((h _).mpr ⟨i,j,rfl,v,w⟩)
  refine ⟨g,t,p.ordinal r,fun i j v w => (q i j v w).imp (fun _ e => e.1),
    fun _ _ _ e => (p.onto _).mpr ⟨_,e⟩,fun _ _ _ _ e f => p.domain.single e f,
    fun _ _ _ _ _ _ e f => (p.lt r e f).trans pair_before,?_⟩
  let P (j : Obj A) := mem j b → lookup g (pair (zero A) j) j
  have w : Wide P := fun j => Defined.arithmetic s
    ((j.mem (.const _ b)).imp ((Expr.const _ g).entry ((Expr.const _ (zero A)).pair j) j))
  refine Wide.induct s (P:=P) w ?_
  intro j ih m
  obtain ⟨v,k,_⟩ := q _ _ l m
  have e : v = j := by
    apply SetTree.ext
    intro y
    rw [p.predecessors _ _ k]
    constructor
    · rintro ⟨x,c,f,t⟩
      obtain ⟨i',j',rfl,_,w⟩ := (h _).mp c
      rcases pair_before.mp f with d|⟨rfl,d⟩
      · exact (SetTree.zero _ _ d).elim
      rwa [p.domain.single t (ih _ d w)]
    intro y₀
    have v₀ := u.1 _ m _ y₀
    exact ⟨_,(h _).mpr ⟨_,_,rfl,l,v₀⟩,pair_before.mpr (.inr ⟨rfl,y₀⟩),ih y y₀ v₀⟩
  exact e ▸ k

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ProductScale.extends (p : ProductScale a b g t) (l : mem j b) : mem j t :=
  p.bound _ _ _ (p.initial _ l)

#print axioms product_scale
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
