import OneYTruth.WeakTR.PortMirrorDrop

/-! Copying preserves the attachment of roots to the host. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.mirror (p : Suffix D u d e) (k : Hooks D v p₀ p₁)
    (n : mem v u) (o : IsOrd u)
    (l : ∀ i j z, D i j → lookup l₀ i z → lookup l₁ j z)
    (w : ∀ i j x y, D i j → lookup f i x → lookup f' j y →
      ∃ c, Word (zero A) c x ∧ Word (zero A) c y ∧ Reflects D lib base x y) :
    Mirrored D lib base v d p₀ f l₀ e p₁ f' l₁ := by
  refine ⟨p.low,p.single,fun t => p.into t,p.total,fun t r => p.lt t r,
    fun t => k t,fun t r => l _ _ _ t r,?_,fun t r q => w _ _ _ _ t r q⟩
  rintro i j t rfl
  exact p.lower t (Le.up (at_zero (member_ord o n)).symm o n)

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

theorem Twin.mirror_hooks (par : Mirrored D lib base y d p₀ f l₀ d' p₁ f' l₁)
    (vis : Preorder (lookup p₀) d) (end₀ : D u u') (path : Trace (lookup p₀) u x)
    (before : mem y x') (pv : Edges p₀ g x u p₂) (pw : Edges p₁ g' x' u' p₃) :
    Hooks (Twin D g g') y p₂ p₃ := by
  rintro v w z ⟨k,i,j,t,r,p⟩
  have a := (sm.coordinates t).2.1
  have m := (par.ends end₀).1
  have eq : i = x ↔ j = x' :=
    ⟨by rintro rfl; exact par.single p win.cut,
      by rintro rfl; exact win.injective sm p win.cut a sm.first⟩
  have rr := sm.root_tile s vis m path pv t
  rw [rr,Encodes.eq pv,Encodes.eq pw]
  have top := lg.ord.1 _ lg.first _ before
  have fix := lg.initial s top
  constructor
  · rintro ⟨_,_,l,b⟩
    obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order r l)
    rcases b with ⟨q,_,n,j₀⟩|⟨q,_,_,next,n,j₀⟩
    · rcases (par.parent p).mp n with ⟨root,rfl⟩|⟨_,h,b⟩
      · have z₀ := (lg.coordinates j₀).2.2.resolve_right
          (fun l => opposite (member_ord lg.ord top) l before)
        subst k
        exact .inl ⟨⟨rfl,root⟩,lg.pos.domain.single j₀ fix⟩
      obtain ⟨_,z₀,g⟩ := Twin.preimage sm lg win b
        (sm.ord.1 _ a _ (vis.back (par.ends p).1 h)) j₀
      exact .inr ⟨_,⟨_,_,t,.inl ⟨q.imp_right (mt eq.mp),_,h,z₀⟩⟩,g⟩
    rcases (par.parent end₀).mp n with ⟨root,_⟩|⟨_,h,b⟩
    · obtain ⟨_,l,_⟩ := vis.over s m path (.inr rfl) sm.first
      exact (root _ l).elim
    obtain ⟨_,z₀,g⟩ := Twin.preimage sm lg win b (vis.back m h) j₀
    exact .inr ⟨_,⟨_,_,t,.inr ⟨eq.mpr q,_,_,next,h,z₀⟩⟩,g⟩
  rintro (⟨⟨rfl,root⟩,rfl⟩|⟨_,⟨_,_,l,b⟩,n⟩)
  · exact ⟨_,_,r,.inl ⟨.inl rfl,_,(par.parent p).mpr (.inl ⟨root,rfl⟩),fix⟩⟩
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order t l)
  refine ⟨_,_,r,?_⟩
  rcases b with ⟨q,_,h,i₀⟩|⟨q,_,_,next,h,i₀⟩
  · obtain ⟨_,l⟩ := win.all _ (sm.coordinates i₀).2.1
    exact .inl ⟨q.imp_right (mt eq.mpr),_,(par.parent p).mpr (.inr ⟨_,h,l⟩),
      Twin.image sm win l i₀ n⟩
  obtain ⟨_,l⟩ := win.all _ (sm.coordinates i₀).2.1
  exact .inr ⟨eq.mp q,_,_,next,(par.parent end₀).mpr (.inr ⟨_,h,l⟩),Twin.image sm win l i₀ n⟩

#print axioms Twin.mirror_hooks


omit [Nonempty R] in
theorem Twin.mirror_siblings (src : Frame u p₀ f l₀) (raw : Frame u' p₁ f' l₁)
    (sp : Mirrored D lib base y u p₀ f l₀ u' p₁ f' l₁) (before : mem y x')
    (l : SiblingEdges p₀ g h p₂) (r : SiblingEdges p₁ g' h' p₃) :
    Hooks (Twin D g g') y p₂ p₃ := by
  rintro v w z ⟨k,i,j,p,q,b⟩
  have t := (sm.coordinates p).1
  have root : RootAt p₂ v ↔ RootAt p₀ i := by
    unfold RootAt
    rw [Encodes.eq l]
    constructor
    · intro n x a
      obtain ⟨_,g⟩ := sm.full t (src.tree.inside _ _ (sp.ends b).1 a)
      exact n _ ⟨_,_,_,p,a,g⟩
    intro n x a
    obtain ⟨_,g,_⟩ := (sibling_iff s src sm (sm.origin s p)).mp a
    exact n _ g
  rw [Encodes.eq r,sibling_iff s raw lg (lg.origin s q),root]
  constructor
  · rintro ⟨_,edge,m⟩
    rcases (sp.parent b).mp edge with ⟨n,rfl⟩|⟨_,a,c⟩
    · exact .inl ⟨n,lg.single _ m (lg.fixed t before)⟩
    obtain ⟨_,d⟩ := sm.full t (sp.ends c).1
    refine .inr ⟨_,?_,Twin.copy s sm lg win c d m⟩
    rw [Encodes.eq l]
    exact ⟨_,_,_,p,a,d⟩
  rintro (⟨n,rfl⟩|⟨_,a,m⟩)
  · exact ⟨_,(sp.parent b).mpr (.inl ⟨n,rfl⟩),lg.fixed t before⟩
  rw [Encodes.eq l,sibling_iff s src sm (sm.origin s p)] at a
  obtain ⟨y,r,t⟩ := a
  obtain ⟨y',c⟩ := sp.all _ (src.tree.inside _ _ (sp.ends b).1 r)
  exact ⟨_,(sp.parent b).mpr (.inr ⟨_,r,c⟩),Twin.forward s sm lg win c t m⟩

#print axioms Twin.mirror_siblings

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
