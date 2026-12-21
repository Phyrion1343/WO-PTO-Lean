import OneYTruth.WeakTR.PortInterval

/-! A left truncation need not shorten an ordinal word. A right truncation does. The proof compares the two actual collapses inside the model. -/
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

namespace Lengths
variable {a' b' c' i' j' k' t' g' d' : Obj A} {α β γ δ : X → Obj A}

theorem compare_at (o : IsOrd b) (c : Cuts a b d) (h : Positions d mem g t)
    (c' : Cuts a' b' d') (h' : Positions d' mem g' t') (o' : IsOrd b')
    (sub : ∀ z, mem z d' → mem z d) (r : mem x d') (p : lookup g' x i)
    (q : lookup g x j) : Le i j := by
  have v := h.ordinal (ordered s o c)
  have w := h'.ordinal (ordered s o' c')
  let P (z : Obj A) := mem z d' → ∀ i j, lookup g' z i → lookup g z j → Le i j
  have m : Wide P := by
    intro X Γ z a
    refine (Defined.arithmetic s (a.mem (.const _ _))).imp (allObj s ?_)
    intro Y Δ π n i b
    refine allObj s ?_
    intro Z Θ ρ k j r
    let x := a.comp ((n.trans k).ground B)
    let y := b.comp (k.ground B)
    exact Defined.arithmetic s (((Expr.const _ _).entry x y).imp
      (((Expr.const _ _).entry x r).imp ((y.mem r).or (y.eq r))))
  have e : ∀ z, P z := by
    refine Wide.induct s (P:=P) m ?_
    intro z ih v' i j a₀ b₀
    have i₀ := member_ord w ((h'.onto _).mpr ⟨_,a₀⟩)
    have j₀ := member_ord v ((h.onto _).mpr ⟨_,b₀⟩)
    rcases SetTree.Build.compare _ _ i₀ j₀ with k|rfl|k
    · exact .inl k
    · exact .inr rfl
    obtain ⟨x,y,t₀,g₀⟩ := (h'.predecessors _ _ a₀ _).mp k
    obtain ⟨r,n,_⟩ := h.at_point (sub _ y)
    have l := (h.predecessors _ _ b₀ _).mpr ⟨x,sub _ y,t₀,n⟩
    exact (SetTree.irrefl _ ((ih _ t₀ y _ _ g₀ n).up j₀ l)).elim
  exact e x r i j p q

theorem Length.compare (p : Length a b t) (q : Length a' b' t')
    (o : IsOrd b) (l : Le a a') (u : Le b' b) : Le t' t := by
  have v := p.ord s o
  have w := q.ord s (u.ord o)
  obtain ⟨d,g,c,h⟩ := p
  obtain ⟨d',g',c',h'⟩ := q
  have sub (z) (v : mem z d') : mem z d := by
    obtain ⟨r,w⟩ := (c' _).mp v
    exact (c _).mpr ⟨l.up (w.ord (u.ord o)) r,w.chain u o⟩
  rcases SetTree.Build.compare _ _ w v with y|rfl|y
  · exact .inl y
  · exact .inr rfl
  obtain ⟨x,b⟩ := (h'.onto _).mp y
  have r := h'.domain.domain b
  obtain ⟨j,k,l⟩ := h.at_point (sub _ r)
  exact (SetTree.irrefl _ ((compare_at s o c h c' h' (u.ord o) sub r b k).up v l)).elim

theorem Length.unique (p : Length a b t) (q : Length a b t') (o : IsOrd b) : t = t' :=
  (q.compare s p o (.inr rfl) (.inr rfl)).same
    (p.compare s q o (.inr rfl) (.inr rfl)) (q.ord s o)

theorem Length.strict (p : Length a b t) (q : Length a' b' t')
    (o : IsOrd b) (l : Le a a') (u : mem b' b) (v : mem a b) : mem t' t := by
  obtain ⟨d,g,c,h⟩ := p
  obtain ⟨i,f,m⟩ := h.at_point ((c _).mpr ⟨v,.inr rfl⟩)
  obtain ⟨d',g',c',h'⟩ := q
  have w := h'.ordinal (ordered s (member_ord o u) c')
  have z := h.ordinal (ordered s o c)
  -- The image of every retained index is below the old last position.
  have sub (x) (r : mem x d') : mem x d ∧ mem x b := by
    obtain ⟨v,t⟩ := (c' _).mp r
    have e := t.up o u
    exact ⟨(c _).mpr ⟨l.up (member_ord o e) v,.inl e⟩,e⟩
  rcases SetTree.Build.compare _ _ w (member_ord z m) with t₀|rfl|t₀
  · exact z.1 _ m _ t₀
  · exact m
  obtain ⟨x,r⟩ := (h'.onto _).mp t₀
  have a₀ := h'.domain.domain r
  obtain ⟨j,k,_⟩ := h.at_point (sub _ a₀).1
  have t₁ := (h.predecessors _ _ f _).mpr ⟨_,(sub _ a₀).1,(sub _ a₀).2,k⟩
  exact (SetTree.irrefl _ ((compare_at s o c h c' h' (member_ord o u)
    (fun x v => (sub x v).1) a₀ r k).up (member_ord z m) t₁)).elim

#print axioms Length.strict
end Lengths
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
