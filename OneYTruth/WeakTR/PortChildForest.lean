import OneYTruth.WeakTR.PortLastChild

/-! All the descendants of a parcel whose roots follow the visible children are hidden. -/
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

variable (sp : Spine D d p₀ e p₁) (vis : Preorder (lookup p₀) d)
    (tr : Preorder (lookup p₁) e)
include sp vis tr

theorem Parcel.hidden {E : Class₂ A} (size : mem d (omega A)) (host : D i v)
    (src : Frame b r f l₀) (par : Parcel E v b r f l₀ e p₁ f' l₁)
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

#print axioms Parcel.hidden

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
