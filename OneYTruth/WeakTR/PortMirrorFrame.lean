import OneYTruth.WeakTR.PortMirrorPoints

/-! A path ending inside the new body never visits the older external R. This also holds for the lower chains. -/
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


variable (src : Tables d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (p₅ : Mirrored D t b u d p₀ f l₀ e p₁ f' l₁)
include p₅

include src raw
variable (under : ∀ i v, D i v → ¬Le v u) (root₀ : ¬Kind l₁ (zero A) (normal A))
include under in
theorem Mirrored.path (t : D i v) (q : D j w) (k : Trace (lookup p₁) v w) :
    Trace (lookup p₀) i j := by
  let E := fun x y => D y x
  have l : WRel E := fun x y => p₅.low y x
  have h : Single E := fun _ _ _ a b => p₅.inj src a b
  refine k.lift s (D:=E) raw.tree.inside (p₅.ends t).2 raw.tree.low l src.tree.low h t q ?_
  intro u z b m r y e n
  have a := raw.tree.inside _ _ m r
  have v := y.tail s raw.tree.inside m raw.tree.low raw.tree.single r e
  have x := v.le s raw.tree.inside a (member_ord raw.tree.ord a)
    (fun _ _ g f => raw.tree.back g f)
  obtain ⟨_,r,p⟩ := p₅.down under n q r x
  exact ⟨_,p,.edge r⟩

theorem Mirrored.chain (t : D i v) (q : D j w) (k : Trace (Link f' c) v w) :
    Trace (Link f c) i j := by
  let E := fun x y => D y x
  have l : WRel E := fun x y => p₅.low y x
  have h : Single E := fun _ _ _ a b => p₅.inj src a b
  refine k.lift s (D:=E) (raw.inside c) (p₅.ends t).2 (link_low s _ _) l
    (link_low s _ _) h t q ?_
  intro u z b m r y e n
  have a := raw.inside c _ _ m r
  have v := y.tail s (raw.inside c) m (link_low s _ _) (raw.words.single _) r e
  have x := v.le s (raw.inside c) a (member_ord raw.tree.ord a)
    (fun _ _ _ f => (raw.prior _ _ _ f).2)
  obtain ⟨_,r,p⟩ := p₅.back src n r (fun k => p₅.off q
    ((show Le w (zero A) from k ▸ x).resolve_left (SetTree.zero _ _)))
  exact ⟨_,p,.edge r⟩

include root₀ under in
theorem Mirrored.frame : Frame d p₀ f l₀ := by
  refine ⟨src.size,src.edges,src.tree,src.full,src.data,src.words,?_,?_,?_,?_,?_⟩
  · intro i j c r
    obtain ⟨_,_,p,q,h⟩ := p₅.sent src raw r
    exact ⟨(p₅.ends p).1,(p₅.lt q p).mpr (raw.prior _ _ _ h).2⟩
  · intro i j c r b x y
    obtain ⟨_,_,p,q,h⟩ := p₅.sent src raw r
    exact p₅.chain s src raw p q (raw.chains _ _ _ h _ x y)
  · intro i j c r
    obtain ⟨_,_,p,q,h⟩ := p₅.sent src raw r
    exact p₅.path s src raw under p q (raw.path _ _ _ h)
  · intro i j c r
    obtain ⟨_,_,_,q,h⟩ := p₅.sent src raw r
    obtain ⟨_,k,l⟩ := raw.targets _ _ _ h
    refine ⟨_,?_,l⟩
    rcases k with ⟨m,o,_,a,b⟩|⟨m,a⟩
    · exact .inl ⟨p₅.kind src raw q m,o,_,p₅.size src q a,b⟩
    exact .inr ⟨p₅.kind src raw q m,p₅.size src q a⟩
  intro i n
  obtain ⟨_,t⟩ := p₅.all _ n
  exact p₅.point src raw under root₀ t

#print axioms Mirrored.frame

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
