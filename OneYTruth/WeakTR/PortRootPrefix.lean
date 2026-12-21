import OneYTruth.WeakTR.PortFocusInvariant

/-! Prefixes ending at a row boundary of a split. The empty prefix admits no turn. -/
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
theorem no_empty_play {o : Obj A} (p : Bad (RunMove J o a) (Diagram (zero A) p₀ f l₀)) :
    False := by
  obtain ⟨F,_,h,r⟩ := p
  have q := r A.raw.zero
  rw [h] at q
  obtain ⟨_,frm,⟨_,_,_,_,g⟩|⟨_,m,_⟩⟩ := RunMove.unpack.mp q
  · exact SetTree.zero _ _ (g.1.inside frm)
  exact SetTree.zero _ _ m.1.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Erase.full (frm : Frame d p₀ f l₀) :
    Erase p₀ f l₀ d (Diagram d p₀ f l₀) :=
  ⟨_,_,_,rfl,frm.edges,frm.full.1,frm.data.1⟩

theorem Frame.front (frm : Frame d p₀ f l₀) (n : Le u d) :
    ∃ z, Erase p₀ f l₀ u z ∧ Framed z := by
  rcases n with n|rfl
  · exact frm.erase s n
  exact ⟨_,Erase.full frm,Framed.unpack.mpr frm⟩

def Boundary (g e u : Obj A) := u = e ∨ ∃ k, lookup g (pair k (zero A)) u

def BadFront (J : Class₂ A) (p f l g e u : Obj A) :=
  Boundary g e u ∧ ∃ z, Erase p f l u z ∧ Bad J z

theorem boundary_def (g₀ : Shown B Γ p) (e₀ : Shown B Γ q) (u₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Boundary (p τ) (q τ) (l τ)) := by
  exact (Defined.or (Defined.arithmetic s (u₀.eq e₀))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.arithmetic s ((g₀.comp (m1.ground B)).entry (h1.pair (Expr.const _ (zero A))) (u₀.comp (m1.ground B))))))


theorem badFront_wide (j : WRel J) (p f l g e : Obj A) :
    Wide (BadFront J p f l g e) := by
  intro X Γ i a
  refine (boundary_def s (.const _ g) (.const _ e) a).and (exObj s ?_)
  intro Y Δ π m y b
  exact (erase_def s (.const _ p) (.const _ f) (.const _ l)
    (a.comp (m.ground B)) b).and (Bad.wide s j b)

#print axioms badFront_wide
#print axioms no_empty_play

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
