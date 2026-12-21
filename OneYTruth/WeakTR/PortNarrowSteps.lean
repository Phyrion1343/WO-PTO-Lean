import OneYTruth.WeakTR.PortNarrow

/-! The open test stays in its original interval, including independent cuts and heat moves. -/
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


variable (base₀ : LocalWords a' f) (frm : Frame d p₀ f l₀)
include base₀

theorem Column.narrow (r₀ : AddressMap x u a b g e h)
    (step₀ : Input f d x u j a t) (n : Le k a)
    (z₀ : Column f h t x u k i z) : Narrow a' z := by
  rcases z₀ with ⟨_,q⟩|⟨_,⟨_,_,p,y⟩|⟨rfl,k₁,m,r,q,_,_,_,_,p,v,c,_,y,u'⟩⟩
  · exact base₀ _ _ q
  · exact (base₀ _ _ p).copy y
  have le : Le k₁ a := .inl (n.down r₀.count r.1)
  obtain ⟨_,_,w₀⟩ := step₀.words.2 _ _ v
  obtain ⟨_,w₁,y'⟩ := step₀.shift s r₀ le (.inr rfl) v w₀
  obtain rfl := moved_unique y y'
  obtain ⟨_,_,b₀⟩ := (Link.address step₀.words v).mp step₀.pay
  have lm := Le.down (w₀.span b₀).2 w₀.finish (step₀.cuts.at_index q).2.1
  exact ((base₀ _ _ v).copy y).splice (base₀ _ _ p) w₁ c (.inl lm) u'

include frm in
omit [Nonempty N] [Nonempty R] in
theorem HotColumn.narrow (fire : Firing d p₀ f l₀ u x c)
    (y : HotColumn f l₀ c h x k i z) : Narrow a' z := by
  rcases y with ⟨_,p⟩|⟨_,⟨_,_,_,_,_,_,p,q⟩|⟨_,_,q,⟨v,t⟩|⟨_,t⟩⟩⟩
  · exact base₀ _ _ p
  · apply AllReal.narrow
    rintro _ _ ⟨_,_,m,_⟩
    exact ⟨_,(triple_inj ((q _).mp m)).2.2⟩
  · obtain ⟨_,_,_,_,_,_,_,m,_,j,r⟩ := t
    have o := (heating_iff s).mp j
    exact (base₀ _ _ q).move r o.single
      ((v.real frm fire (frm.full.domain q) q).stays m o.pivot _ _)
  exact (base₀ _ _ q).copy t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Divide.narrow (r : Divide d p₀ f l₀ x m a z) : Scope a' z := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,k,_,p,_⟩ := r
  apply Scope.at_diagram.mpr
  intro i z t
  obtain ⟨_,_,_,_,g,l,c⟩ := (Exact.get p).mp t
  exact (base₀ _ _ l).copy c

include frm
theorem BareMove.narrow {o : Obj A} (r : BareMove o d p₀ f l₀ u z) : Scope a' z := by
  rcases r with ⟨_,_,_,rfl,_,p,_⟩|⟨_,_,_,_,_,l,_,_,_,v⟩|⟨_,_,h⟩|⟨_,_,_,_,_,_,rfl,_,p,_⟩
  · exact Scope.at_diagram.mpr fun _ _ m => base₀ _ _ (p.get.mp m).2
  · obtain ⟨_,_,_,_,_,cuts,m,_,_,_,rfl,_,b,_⟩ := v
    have a := (packed_iff s).mp m
    apply Scope.at_diagram.mpr
    intro i z t
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact Column.narrow s base₀ a (frm.input l cuts) n y
  · obtain ⟨fire,_,_,_,_,_,_,_,_,_,rfl,m,_,b,_⟩ := h
    apply Scope.at_diagram.mpr
    intro i z t
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    exact HotColumn.narrow s base₀ frm fire y
  exact Scope.at_diagram.mpr fun _ _ m => base₀ _ _ (p.get.mp m).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Act.narrow {o : Obj A} (r : Act J o a p₀ f l₀ u z) :
    Scope a' z := by
  obtain ⟨v,_,_,_,_,x,_,j,l,_,_,_,_,_,_,_,_,_,_,_,q,t,h,rfl,_,_,y⟩ := r
  obtain rfl := frm.full.single h x
  obtain ⟨_,_,b⟩ := frm.words.2 _ _ h
  have lim := Le.down (l.position b).2 b.finish l.bound
  apply Scope.at_diagram.mpr
  intro i z p
  rcases ((Exact.get y).mp p).2 with ⟨_,k⟩|⟨_,_,_,k,u⟩
  · exact base₀ _ _ k
  exact u.narrow (base₀ _ _ h) b (.inl lim)


#print axioms BareMove.narrow
#print axioms Act.narrow

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
