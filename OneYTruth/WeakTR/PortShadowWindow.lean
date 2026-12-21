import OneYTruth.WeakTR.PortShadowTrim

/-! A visible split has whole parcels on either side of its cut. A split at zero has no extra copies. -/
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

variable {arity : Obj A}

section
variable (sp : Spine D d p₀ e p₁) (vis : Preorder (lookup p₀) d)
    (tr : Preorder (lookup p₁) e)
include sp vis tr

theorem Mirrored.hidden {E : Class₂ A} (size : mem d (omega A)) (host : D i v)
    (src : Frame b r f l₀) (par : Mirrored E lib arity v b r f l₀ e p₁ f' l₁)
    (outside : ∀ j z, E j z → ∀ k, ¬ D k z)
    (after : ∀ j z, E j z → ∀ k w, D k w → lookup p₀ k i → mem w z)
    (q : E j w) : Hidden D p₀ p₁ i w := by
  obtain ⟨c,rfl⟩ := code_row s sp.low sp.single size (fun _ _ t => (sp.ends t).1)
  let P j := ∀ w, E j w → Hidden (Image c (zero A)) p₀ p₁ i w
  have low : Wide P := by
    intro X Γ j a
    refine allObj s ?_
    intro Y Δ π m w b
    exact (par.low (a.comp (m.ground B)) b).imp
      (hidden_low s (.const _ c) (.const _ p₀) (.const _ p₁) (.const _ i) b)
  refine Wide.induct s (P:=P) low ?_ j w q
  intro j ih w m
  by_cases t : RootAt r j
  · exact Hidden.child s sp vis tr host (par.ends m).2
      ((par.parent m).mpr (.inl ⟨t,rfl⟩)) (outside _ _ m) (after _ _ m)
  obtain ⟨k,r⟩ : ∃ k, lookup r j k := Classical.byContradiction fun a =>
    t fun _ q => a ⟨_,q⟩
  have n := (par.ends m).1
  obtain ⟨x,b⟩ := par.all _ (src.tree.inside _ _ n r)
  exact (ih k (src.tree.back n r) x b).descend s sp vis tr (par.ends m).2
    (.edge ((par.parent m).mpr (.inr ⟨_,r,b⟩)))

end

section
structure Slab (D : Class₂ A) (d d' p x x' u u' a : Obj A) : Prop where
  cut : D x x'
  locked : x' = zero A → a = zero A
  active : ∃ v, Register.Later v d' ∧ Trace (lookup p) v x'
  endpt : (u = d ∧ u' = d') ∨ D u u' ∧ Register.Later u' d'

variable (pr : Shadow lib arity J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : Slab D d d' p₁ x x' u u' a)
include pr cw

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slab.block : BlockMap D x u x' u' := by
  rcases cw.endpt with ⟨rfl,rfl⟩|⟨q,_⟩
  · exact pr.spine.whole cw.cut
  exact pr.spine.block pr.vis.tree.ord cw.cut q

omit pr in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slab.limit : Le u' d' :=
  cw.endpt.elim (fun t => .inr t.2) (fun t => .inl t.2.1)

theorem Slab.keep (q : Hidden D p₀ p₁ i z) (n : mem z d') :
    mem z u' ∧ mem i u := by
  obtain ⟨v,t,_⟩ := q.1
  rcases cw.endpt with ⟨rfl,rfl⟩|⟨p,r⟩
  · exact ⟨n,(pr.spine.ends t).1⟩
  have l := (r.2 _ n).resolve_right (by
    rintro rfl
    exact q.not_visible s pr.spine pr.vis.tree pr.raw.tree p)
  exact ⟨l,((q.cut s pr.spine pr.vis.tree pr.raw.tree n p).mp l).1⟩

theorem Slab.before (q : Hidden D p₀ p₁ i z) (n : mem z d') :
    mem z x' ↔ mem i x := by
  obtain ⟨_,r,t⟩ := cw.active
  rw [q.cut s pr.spine pr.vis.tree pr.raw.tree n cw.cut]
  refine ⟨And.left,fun l => ⟨l,fun v => ?_⟩⟩
  exact pr.spine.no_older s pr.vis.tree pr.raw.tree cw.cut t r v
    (by rintro rfl; exact SetTree.irrefl _ l) n q

theorem Slab.side (q : Hidden D p₀ p₁ i z) (n : mem z d') :
    Le x' z ↔ Le x i := by
  obtain ⟨v,t,_⟩ := q.1
  constructor
  · intro l
    rcases SetTree.Build.compare _ _ (member_ord pr.vis.tree.ord (pr.spine.ends cw.cut).1)
        (member_ord pr.vis.tree.ord (pr.spine.ends t).1) with a|a|a
    · exact .inl a
    · exact .inr a
    exact (opposite (member_ord pr.raw.tree.ord n) l ((cw.before s pr q n).mpr a)).elim
  exact fun l => .inl ((pr.spine.le cw.cut t l).up
    (member_ord pr.raw.tree.ord n) (q.after t))

end

section
variable (pr : Shadow lib arity J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : Slab D d d' p₁ x x' u u' a)
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg

omit [Nonempty R] cw in
theorem Slab.hidden_tile (owner : lookup g' (pair k j) v) (t : D i j)
    (q : Hidden D p₀ p₁ i z) (n : mem z d') (p : Image h' k z w) :
    lookup g' (pair k z) w := by
  have l := (lg.coordinates owner).2.2
  exact lg.tile s p (l.imp_right fun r =>
    .inl (r.up (member_ord pr.raw.tree.ord n) (q.after t)))

variable (ed : CopyEdges D p₁ g' h' x' u' u d' p₃)
include ed

theorem Slab.edge (q : Hidden D p₀ p₁ i z)
    (t : lookup g' (pair k z) w) (m : lookup p₁ z j)
    (r : lookup g' (pair k j) v) : lookup p₃ w v := by
  rcases ed with a|⟨_,_,a⟩
  · rw [Encodes.eq a]
    exact ⟨_,_,_,t,m,lg.origin s r⟩
  have ne : z ≠ x' := by
    rintro rfl
    exact q.not_visible s pr.spine pr.vis.tree pr.raw.tree cw.cut
  rw [Encodes.eq a]
  exact ⟨_,_,t,.inl ⟨.inr ne,_,m,r⟩⟩

theorem Slab.child_before (t : D i j)
    (q : Hidden D p₀ p₁ i z) (n : mem z d')
    (host : lookup g' (pair k j) v) (a₀ : lookup g' (pair k z) w)
    (c₀ : D i' j') (a₁ : lookup g' (pair k' j') w') (p : lookup p₃ w' v) :
    mem w' w := by
  have first : ∀ y, lookup p₁ j' y → y = j → mem j' z := by
    rintro _ m rfl
    obtain ⟨_,r,b⟩ := (pr.spine.parent c₀).mp m
    obtain rfl := pr.spine.inj pr.vis.tree.ord b t
    exact q.2.2 _ _ c₀ (.edge r)
  rcases ed with b|⟨end₀,last,b⟩
  · rw [Encodes.eq b] at p
    obtain ⟨_,_,parent,y,m,r⟩ := p
    obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order a₁ y)
    have eq := lg.origin_eq s r (lg.origin s host)
    subst parent
    have l := first _ m rfl
    rcases (lg.coordinates a₁).2.2 with u₀|u₀
    · subst k'
      rcases (at_zero ((lg.coordinates a₀).1.ord lg.count)).symm with h|h
      · exact (lg.lt a₁ a₀).mpr (.inl h)
      subst k
      exact (lg.row_lt a₁ a₀).mpr l
    have h := u₀.up (member_ord lg.ord (lg.coordinates a₀).2.1) l
    have r₀ : Le x' j := by
      rcases SetTree.Build.compare _ _ (member_ord lg.ord lg.first)
          (member_ord lg.ord (lg.coordinates host).2.1) with d|d|d
      · exact .inl d
      · exact .inr d
      have a := (cw.before s pr q n).mpr ((pr.spine.lt t cw.cut).mpr d)
      exact (SetTree.irrefl _ ((member_ord lg.ord lg.first).1 _ a _ h)).elim
    obtain ⟨rfl,_⟩ := pair_split (lg.pos.injective lg.order (lg.block r r₀) host)
    exact (lg.row_lt a₁ a₀).mpr l
  rw [Encodes.eq b] at p
  obtain ⟨_,_,y,l⟩ := p
  obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order a₁ y)
  rcases l with ⟨_,_,m,r⟩|⟨_,_,_,_,m,r⟩
  · obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order r host)
    exact (lg.row_lt a₁ a₀).mpr (first _ m rfl)
  obtain ⟨_,rfl⟩ := pair_split (lg.pos.injective lg.order r host)
  obtain ⟨_,p,b⟩ := (pr.spine.parent end₀).mp m
  obtain rfl := pr.spine.inj pr.vis.tree.ord b t
  exact (Spine.clean pr.raw.tree end₀ last (.edge p) n q).elim

end

#print axioms Slab.child_before

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
