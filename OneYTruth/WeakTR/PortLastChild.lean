import OneYTruth.WeakTR.PortHiddenSplit

/-! The last-child condition only needs checking at the roots of the attached forest and the visible children of its host. -/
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

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}


theorem Row.final_edge (p : Row K d) (h : Trace K x y) (l : mem x d) (ne : x ≠ y) :
    ∃ j, Trace K x j ∧ K j y := by
  let Q v := x = v ∨ ∃ j, Trace K x j ∧ K j v
  have w : Wide Q := by
    intro X Γ z a
    refine (Defined.arithmetic s ((Expr.const _ x).eq a)).or (exObj s ?_)
    intro Y Δ π m j b
    exact (trace_low s p.low (.const _ x) b).and (p.low b (a.comp (m.ground B)))
  refine (h.induct s (S:=Q) p.inside l w (.inl rfl) ?_).resolve_left ne
  rintro v z _ r (rfl|⟨_,u,k⟩)
  · exact .inr ⟨_,.refl _ _,r⟩
  exact .inr ⟨_,u.trans (.edge k),r⟩

variable (sp : Spine D d p₀ e p₁) (vis : Preorder (lookup p₀) d)
    (tr : Preorder (lookup p₁) e)
include sp vis tr

theorem Hidden.descend (k : Hidden D p₀ p₁ i z) (m : mem w e)
    (q : Trace (lookup p₁) w z) : Hidden D p₀ p₁ i w := by
  obtain ⟨v,p,h⟩ := k.1
  have r := q.trans h
  have l := q.le s tr.inside m (member_ord tr.ord m) (fun _ _ a b => tr.back a b)
  refine ⟨⟨_,p,r⟩,?_,fun _ _ b t => l.down (member_ord tr.ord m) (k.2.2 _ _ b t)⟩
  intro j u a t
  rcases SetTree.Build.compare _ _ (member_ord tr.ord (sp.ends a).2)
    (member_ord tr.ord (q.inside m tr.inside)) with f|f|f
  · exact k.2.1 _ _ a (tr.trace_interval s m t l (.inl f))
  · subst u
    exact (k.not_visible s sp vis tr a).elim
  have y := tr.trace_interval s m r (t.le s tr.inside m
    (member_ord tr.ord m) (fun _ _ a b => tr.back a b))
    (.inl ((member_ord tr.ord (sp.ends a).2).1 _ f _ (k.after p)))
  exact (SetTree.irrefl _ ((member_ord tr.ord (sp.ends a).2).1 _ f _
    (k.2.2 _ _ a (sp.down s vis tr a p y)))).elim


theorem Hidden.child (host : D i v) (m : mem z e) (edge : lookup p₁ z v)
    (outside : ∀ j, ¬ D j z)
    (after : ∀ j w, D j w → lookup p₀ j i → mem w z) : Hidden D p₀ p₁ i z := by
  refine ⟨⟨_,host,.edge edge⟩,?_,?_⟩
  · intro j w a t
    exact sp.down s vis tr host a
      (t.tail s tr.inside m tr.low tr.single edge (by rintro rfl; exact outside j a))
  intro j w a t
  by_cases n : j = i
  · subst j
    exact sp.single host a ▸ tr.back m edge
  obtain ⟨k,h,r⟩ := vis.toRow.final_edge s t (sp.ends a).1 n
  obtain ⟨u,b⟩ := sp.all _ (h.inside (sp.ends a).1 vis.inside)
  have g := after _ _ b r
  rcases SetTree.Build.compare _ _ (member_ord tr.ord (sp.ends a).2) (member_ord tr.ord m)
    with l|l|l
  · exact l
  · subst w
    exact (outside j a).elim
  have q := tr.trace_interval s (sp.ends a).2 (sp.up s vis tr a b h) (.inl l) (.inl g)
  have u₀ := q.tail s tr.inside m tr.low tr.single edge (fun h => SetTree.irrefl _ (h ▸ g))
  have c := u₀.le s tr.inside (sp.ends host).2 (member_ord tr.ord (sp.ends host).2)
    (fun _ _ t r => tr.back t r)
  exact (SetTree.irrefl _ (c.down (member_ord tr.ord (sp.ends host).2)
    ((sp.lt host b).mp (vis.back (sp.ends b).1 r)))).elim

#print axioms Hidden.child
#print axioms Hidden.descend

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
