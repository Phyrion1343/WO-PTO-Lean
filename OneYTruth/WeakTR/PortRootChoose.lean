import OneYTruth.WeakTR.PortRootRow

/-! Use the shortest bad prefix to choose one split at the root with a bad continuation. -/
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

theorem choose_root (low : WRel J) (src : Frame d p₀ f l₀)
    (q : Divide d p₀ f l₀ (zero A) m a y) (bad : Bad (SimplePlay J b) y) :
    ∃ z, Divide d p₀ f l₀ (zero A) m (zero A) z ∧ Bad (SimplePlay J b) z := by
  obtain ⟨ex,_,g,e,_,p₁,f',l₁,rfl,t,ed,wd,lab⟩ := q
  have r₀ := (packed_iff s).mp t
  have raw := sibling_frame s src ex r₀ wd lab ed
  have play : WRel (SimplePlay J b) := RunMove.low s low (tag₂ A) b
  obtain ⟨u,o,⟨bound,z,p,bz⟩,least⟩ := Wide.minimal s (P:=BadFront (SimplePlay J b) p₁ f' l₁ g e)
    (badFront_wide s play _ _ _ _ _) ⟨e,raw.tree.ord,.inl rfl,_,Erase.full raw,bad⟩
  have pos : mem (zero A) u := by
    rcases at_zero o with rfl|h
    · obtain ⟨_,_,_,rfl,_⟩ := p
      exact (no_empty_play bz).elim
    exact h
  obtain ⟨k,v,fin,start⟩ := bound.last s r₀ pos
  obtain ⟨_,del,_⟩ := raw.erase s ((r₀.pos.onto _).mpr ⟨_,start⟩)
  have ok : ∀ y, Erase p₁ f' l₁ v y → ¬Bad (SimplePlay J b) y := fun _ r t =>
    least _ ((fin.before r₀ start).mpr (.inr rfl)) ⟨.inr ⟨_,start⟩,_,r,t⟩
  obtain ⟨_,m',sum⟩ := fin.sum s r₀ src ex wd lab ed start p del
  exact ⟨_,m',sum.bad_right s low (tag₁₂ A).symm (ok _ del) bz⟩

#print axioms choose_root
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
