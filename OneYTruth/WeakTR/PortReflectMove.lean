import OneYTruth.WeakTR.PortReflectMotion

/-! Internal addresses move in parallel, while old-root references remain fixed. -/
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


variable {M E : Class₂ A}
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.motion (q : Reflects D t b f w)
    (g : ReflectMotion D K M E L d e f w)
    (p : Word (zero A) d f) (u : Word (zero A) d w)
    (p' : Word (zero A) e f') (u' : Word (zero A) e w')
    (l : Transport L K f f') (h : Transport L M w w') : Reflects E t b f' w' := by
  intro a c x m
  obtain ⟨i,j,y,k,sa,sb,r⟩ := l.spec.mp m
  have z := p.limits k
  have o := z.2.2.ord p.finish
  have fixed := g.stays _ _ _ k
  rcases q _ _ _ k with ⟨_,_,rfl,v,n⟩|⟨_,_,rfl,m'⟩|⟨rfl,rfl,rfl,c₀⟩|⟨_,rfl,o₀,b₀,e₀,p₀⟩
  · obtain ⟨x',y',rfl⟩ := r.real
    obtain ⟨_,_,m₀,_⟩ := n j ⟨z.2.1,.inr rfl⟩
    obtain ⟨_,g₀⟩ := g.onRaw _ _ _ m₀
    refine .inl ⟨_,_,rfl,g.square _ _ _ _ v y' g₀,?_⟩
    intro v₀ s
    obtain ⟨_,pl⟩ := g.cuts.onto _ (p'.span ⟨m,s⟩)
    obtain ⟨a,b⟩ := p.both k
    exact (h.address u pl g.cuts).mpr ⟨_,n _ ⟨(pl.2 _ _ a sa).1.mpr s.1,
      (pl.2 _ _ b sb).2.mpr s.2⟩,g₀⟩
  · obtain rfl := r.off (private_ne _ _)
    have y := StillBelow.stays g.stays p _ _ _ k (private_ne _ _)
    obtain rfl := g.cuts.single y.1 sa
    obtain rfl := g.cuts.single y.2 sb
    exact .inr (.inl ⟨_,_,rfl,h.spec.mpr ⟨_,_,_,m',sa,sb,.inr ⟨private_ne _ _,rfl⟩⟩⟩)
  · have no := Outside.ne (show Outside (formal A) from .inl rfl)
    obtain rfl := r.off no
    obtain rfl := g.cuts.single g.cuts.start sa
    obtain rfl := g.cuts.single (fixed no _ (.inr rfl)) sb
    obtain ⟨_,t,y₀⟩ := g.send u h ⟨z_one _,z.2.2⟩ (fixed no) c₀
    obtain rfl := g.right g.root t
    exact .inr (.inr (.inl ⟨rfl,rfl,rfl,y₀⟩))
  obtain rfl := r.off (private_ne _ _)
  have fix := fixed (private_ne _ _)
  obtain rfl := g.cuts.single (fix _ (.inl z.2.1)) sa
  obtain rfl := g.cuts.single (fix _ (.inr rfl)) sb
  obtain ⟨_,c₀⟩ := p₀.2.2.1
  obtain ⟨_,h₀,y₀⟩ := g.send u h ⟨p₀.1,.inl (z.2.2.down u.finish z.2.1)⟩
    (fun _ l => fix _ (l.chain (.inl z.2.1) o)) c₀
  refine .inr (.inr (.inr ⟨_,rfl,o₀,b₀,e₀,p₀.1,?_,⟨_,y₀⟩,?_⟩))
  · intro v s
    exact g.old u h s (p.span ⟨k,s⟩) p₀ (fun _ l => fix _ (l.chain s.2 o)) u'
  exact p₀.2.2.2.imp id (fun n a => n ((g.off _ _ h₀ (Address.unique u' y₀ a)) ▸ c₀))

#print axioms Reflects.motion

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
