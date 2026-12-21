import OneYTruth.WeakTR.GoodRanks

/-! Transport nontermination between definable games. A silent move must consume a smaller ordinal on the same fibre. -/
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

variable {L D : Class₂ A} {S : Obj A → Prop}

theorem least_cost (p : Wide S) (d : WRel D)
    (e : ∃ x i, S x ∧ D x i ∧ SetTree.Build.Ord i) :
    ∃ x i, S x ∧ D x i ∧ SetTree.Build.Ord i ∧
      ∀ y j, S y → D y j → ¬mem j i := by
  let Q i := ∃ x, S x ∧ D x i
  have t : Wide Q := by
    intro X Γ i h
    refine exObj s ?_
    intro Y Δ π m x k
    exact (p k).and (d k (h.comp (m.ground B)))
  obtain ⟨x,i,h,k,o⟩ := e
  obtain ⟨j,u,⟨y,v,w⟩,r⟩ := Wide.minimal s (P:=Q) t ⟨i,o,x,h,k⟩
  exact ⟨y,j,v,w,u,fun z l a b g => r l g ⟨z,a,b⟩⟩

theorem simulate (p : WRel J) (q : WRel K) (r : WRel L)
    (step : ∀ x y, L x y → Bad J x → ∃ u v, Bad J u ∧ L u v ∧ K y v)
    (a : L x y) (h : Bad J x) : Bad K y := by
  let T z := ∃ x, Bad J x ∧ L x z
  have w : Wide T := by
    intro X Γ z b
    refine exObj s ?_
    intro Y Δ π m x c
    exact (Bad.wide s (J:=J) p c).and (r c (b.comp (m.ground B)))
  refine bad_of_persists s (J:=K) (S:=T) q w ?_ ⟨x,h,a⟩
  rintro z ⟨b,k,f⟩
  obtain ⟨u,v,c,d,e⟩ := step _ _ f k
  exact ⟨v,e,u,c,d⟩

theorem stutter (p : WRel J) (q : WRel K) (r : WRel L) (d : WRel D)
    (total : ∀ x y, L x y → Bad J x → ∃ i, D (pair x y) i ∧ SetTree.Build.Ord i)
    (step : ∀ x y i, L x y → Bad J x → D (pair x y) i →
      ∃ u v, Bad J u ∧ L u v ∧ (K y v ∨ v = y ∧ ∃ j, D (pair u y) j ∧ mem j i))
    (a : L x y) (h : Bad J x) : Bad K y := by
  refine simulate s (J:=J) (K:=K) (L:=L) p q r ?_ a h
  intro x y b c
  let S x := Bad J x ∧ L x y
  let E x := D (pair x y)
  have w : Wide S := fun z => (Bad.wide s (J:=J) p z).and (r z (.const _ y))
  have t : WRel E := fun z i => d (z.pair (.const _ y)) i
  obtain ⟨i,k,o⟩ := total _ _ b c
  obtain ⟨z,j,⟨e,f⟩,u,_,m⟩ :=
    least_cost s (S:=S) (D:=E) w t ⟨x,i,⟨c,b⟩,k,o⟩
  obtain ⟨l,v,g,a,h⟩ := step _ _ _ f e u
  rcases h with h | ⟨rfl,j',t',m'⟩
  · exact ⟨l,v,g,a,h⟩
  exact (m _ _ ⟨g,a⟩ t' m').elim

#print axioms stutter
end Play
end Countable
end Inner

end OneY.WeakTR.Source
