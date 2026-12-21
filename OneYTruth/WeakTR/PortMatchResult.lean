import OneYTruth.WeakTR.PortMatchSeam

/-! Right-to-left simulation for ordinary payments and splits of exposed marks. -/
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

variable (cmp₀ : Aligned L d f f') (frm : Frame d p₀ f' l₀)
include cmp₀ frm

theorem Aligned.result (p : Link f' j u x) (q : Result p₀ f' l₀ u x j t z) :
    ∃ y, Result p₀ f l₀ u x j t y ∧ AlignedState L y z := by
  obtain ⟨_,_,_,_,_,w,r,_,_,_,rfl,b,v,l⟩ := q
  have a := (packed_iff s).mp r
  have step := frm.input p w
  have step' := cmp₀.input frm step
  obtain ⟨_,_,v'⟩ := step'.assemble s a
  have left := step'.frame s a v' l (cmp₀.frame frm) b
  have right := step.frame s a v l frm b
  refine ⟨_,⟨_,_,_,_,_,step'.cuts,r,_,_,_,rfl,b,v',l⟩,_,_,_,_,_,rfl,rfl,left,right,
    cmp₀.off,left.full,right.full,?_⟩
  intro i w w' p q
  obtain ⟨_,k,j,t,h⟩ := (Exact.get v).mp q
  obtain ⟨m,n,_⟩ := a.coordinates t
  exact cmp₀.column s frm a step m n ((assembled a v' t).mp p) h

theorem Aligned.divide (q : Divide d p₀ f' l₀ x m a z) :
    ∃ y, Divide d p₀ f l₀ x m a y ∧ AlignedState L y z := by
  obtain ⟨o,_,_,_,_,_,_,_,rfl,b,u,w,l⟩ := q
  have h := (packed_iff s).mp b
  obtain ⟨_,v⟩ := sibling_words s (cmp₀.frame frm) h
  have left := sibling_frame s (cmp₀.frame frm) o h v l u
  have right := sibling_frame s frm o h w l u
  refine ⟨_,⟨o,_,_,_,_,_,_,_,rfl,b,u,v,l⟩,_,_,_,_,_,rfl,rfl,left,right,
    cmp₀.off,left.full,right.full,?_⟩
  intro i w₀ w₁ p q
  obtain ⟨_,k,j,_,t,m,y⟩ := (Exact.get w).mp q
  obtain ⟨n,r,_⟩ := h.coordinates t
  obtain ⟨_,p₀⟩ := (cmp₀.left.2 _ r).exists
  obtain ⟨_,a,_,_⟩ := cmp₀.pair p₀ m
  obtain ⟨_,c,_,b⟩ := v.change s (cmp₀.frame frm) h (h.origin s t) p₀ a
  obtain rfl := left.full.single p c
  exact cmp₀.copied s frm h n r p₀ m b y

#print axioms Aligned.result
#print axioms Aligned.divide
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
