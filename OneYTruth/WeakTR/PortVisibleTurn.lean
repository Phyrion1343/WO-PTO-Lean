import OneYTruth.WeakTR.PortProjectAct

/-! Bare moves that keep the same game rules lift to the visible spine. -/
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


variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (last₀ : D u u') (tip₀ : Bare d' p₁ l₁ u')
include pr cl nums last₀ tip₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] cl nums tip₀ in
theorem Projection.resetAt {o : Obj A} (k : ResetAt o f' l₁ u') :
    ResetAt o f l₀ u := by
  rcases k with ⟨n,m⟩|⟨n,m,t⟩
  · exact .inl ⟨n,pr.no_links last₀ m⟩
  obtain ⟨_,q,p⟩ := (pr.columns.links pr.vis pr.raw last₀).mp t
  obtain rfl := (pr.root p).mpr rfl
  exact .inr ⟨n,pr.columns.can pr.vis pr.raw last₀ m,q⟩

theorem Projection.visible_bare {o : Obj A} (q : BareMove o d' p₁ f' l₁ u' y)
    (tgt : Framed y) :
    ∃ z, Project J scene key out top y z ∧ Framed z ∧ BareMove o d p₀ f l₀ u z := by
  rcases q with q|q|⟨x,c,q⟩|⟨r,_,m,t⟩
  · obtain ⟨_,l,v,p⟩ := pr.delete s last₀ tip₀ q
    exact ⟨_,p,v,.inl l⟩
  · obtain ⟨_,l,v,p⟩ := pr.real s cl nums last₀ tip₀ q
    exact ⟨_,l,v,.inr (.inl p)⟩
  · obtain ⟨_,_,l,v,p⟩ := pr.heat s cl nums last₀ tip₀ q tgt
    exact ⟨_,l,v,.inr (.inr (.inl ⟨_,_,p⟩))⟩
  obtain ⟨_,l,v,p⟩ := pr.delta s last₀ tip₀ t
  exact ⟨_,p,v,.inr (.inr (.inr ⟨pr.resetAt last₀ r,_,m,l⟩))⟩

theorem Projection.visible_turn {o : Obj A} (n : ¬ (o = tag₁ A ∧ u' = zero A))
    (q : BareMove o d' p₁ f' l₁ u' y ∨ Act K o a p₁ f' l₁ u' y) (tgt : Framed y) :
    ∃ z, Project J scene key out top y z ∧ RunMove K o a (Diagram d p₀ f l₀) z := by
  have b := pr.bare s last₀ tip₀
  have ne := fun t : o = tag₁ A ∧ u = zero A => n ⟨t.1,(pr.root last₀).mp t.2⟩
  rcases q with q|q
  · obtain ⟨_,l,v,p⟩ := pr.visible_bare s cl nums last₀ tip₀ q tgt
    exact ⟨_,l,RunMove.unpack.mpr ⟨v,pr.vis,.inr ⟨_,b,ne,.inl p⟩⟩⟩
  obtain ⟨_,l,v,p⟩ := pr.act s cl nums last₀ tip₀ q tgt
  exact ⟨_,l,RunMove.unpack.mpr ⟨v,pr.vis,.inr ⟨_,b,ne,.inr p⟩⟩⟩

#print axioms Projection.visible_turn

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
