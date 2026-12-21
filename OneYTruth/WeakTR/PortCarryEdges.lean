import OneYTruth.WeakTR.PortParcelRow

/-! Parent transport through a split or through the payment window. -/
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


def CopyEdges (D : Class₂ A) (p g h x u v e q : Obj A) :=
  SiblingEdges p g h q ∨
    (D v u ∧ Register.Later u e ∧ Edges p g x u q)

variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : CopyWindow D d d' p₁ x x' u u')
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg

omit [Nonempty R] cw in
theorem CopyWindow.hidden_tile (owner : lookup g' (pair k j) v) (t : D i j)
    (q : Hidden D p₀ p₁ i z) (n : mem z d') (p : Image h' k z w) :
    lookup g' (pair k z) w := by
  have l := (lg.coordinates owner).2.2
  exact lg.tile s p (l.imp_right fun r =>
    .inl (r.up (member_ord pr.raw.tree.ord n) (q.after t)))

variable (ed : CopyEdges D p₁ g' h' x' u' u d' p₃)
include ed

theorem CopyWindow.edge (q : Hidden D p₀ p₁ i z)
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

theorem CopyWindow.child_before (t : D i j)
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

#print axioms CopyWindow.child_before

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
