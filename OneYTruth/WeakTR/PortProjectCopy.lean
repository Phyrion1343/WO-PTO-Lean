import OneYTruth.WeakTR.PortCarryReceipt

/-! The history projection commutes with simultaneous copying of the two windows. -/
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
    (cw : CopyWindow D d d' p₁ x x' u u')
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg
variable (ed : CopyEdges D p₁ g' h' x' u' u d' p₃)
    (wd : CopyWords f' l₁ g' h' x' u' e' W₁)
    (lab : Labels l₁ g' e' l₃ ∨ ∃ m, SiblingData l₁ g' x' m e' l₃)
    (raw : Frame e' p₃ W₁ l₃)
include ed wd lab raw
variable (sm : AddressMap x u a b g e h)
    (sp : Spine (Twin D g g') e p₂ e' p₃)
    (view : Frame e p₂ W₀ l₂)
include sm sp view

theorem CopyWindow.project
    (words : ∀ {v w y z}, Twin D g g' v w → lookup W₀ v y → lookup W₁ w z →
      Transport Eq (Twin D g g') y z)
    (kinds : ∀ {v w r}, Twin D g g' v w → Kind l₃ w r → Kind l₂ v r)
    (marks : ∀ {k i j v w m n}, lookup g (pair k i) v → lookup g' (pair k j) w →
      D i j → MarkAt l₃ w m → MarkAt l₂ v n →
      Receipt J D scene key out top p₀ i j d' p₁ f' l₁ m n) :
    Projection J (Twin D g g') scene key out top e p₂ W₀ l₂ e' p₃ W₁ l₃ := by
  refine ⟨view,raw,sp,?_,fun t => words t,fun t => kinds t,?_⟩
  · intro w n
    rcases cw.cover s pr lg ed wd lab raw sm sp view.tree w n with t|⟨_,_,_,_,_,_,_,_,q⟩
    · exact .inl t
    exact .inr ⟨_,q⟩
  rintro _ _ _ _ ⟨_,_,_,l,r,t⟩ m n
  exact cw.receipt s pr lg ed wd lab raw sm sp view.tree t l r (marks l r t m n)

omit lab in
theorem CopyWindow.fixed
    (left : Labels l₀ g e l₂) (right : Labels l₁ g' e' l₃)
    (words : ∀ {v w y z}, Twin D g g' v w → lookup W₀ v y → lookup W₁ w z →
      Transport Eq (Twin D g g') y z) :
    Projection J (Twin D g g') scene key out top e p₂ W₀ l₂ e' p₃ W₁ l₃ := by
  refine cw.project s pr lg ed wd (.inl right) raw sm sp view words ?_ ?_
  · rintro _ _ _ ⟨_,_,_,l,r,t⟩ ⟨_,q⟩
    obtain ⟨_,h⟩ := pr.kind t ⟨_,(label_at lg right r).mp q⟩
    exact ⟨_,(label_at sm left l).mpr h⟩
  rintro _ _ _ _ _ _ _ l r t ⟨_,m⟩ ⟨_,n⟩
  exact pr.charge t ⟨_,(label_at lg right r).mp m⟩ ⟨_,(label_at sm left l).mp n⟩

#print axioms CopyWindow.fixed

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
