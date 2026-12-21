import OneYTruth.WeakTR.PortVisibleTurn

/-! Both comparisons share the same hidden turns and visible splits. -/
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


variable {o o' : Obj A}
variable (pr : Projection (RunMove J o r) D scene g h top d p₀ f l₀ e p₁ f' l₁)
    (bk : Register.Ledger (RunMove J o r) K scene a g k top h c)
    (fr : Frozen (RunMove J o r) J r scene top good lib)
    (free₀ : o ≠ tag₁ A)
include pr bk fr free₀

theorem Projection.split_step
    (inside : mem (Diagram e p₁ f' l₁) scene) (lab : Labelled (Diagram e p₁ f' l₁))
    (tgt : Framed y) (iy : mem y scene) (ly : Labelled y)
    (q : Divide e p₁ f' l₁ x' m n₀ y)
    (lock : o' = tag₁ A ∧ x' = zero A → n₀ = zero A) :
    ∃ z, Project (RunMove J o r) scene g h top y z ∧ RunMove J o' r (Diagram d p₀ f l₀) z := by
  have mk := scene_marked fr inside lab
  obtain ⟨_,n,t⟩ := q.1.1
  rcases pr.cover _ (t.inside n.1 pr.raw.tree.inside) with ⟨x,p⟩|⟨_,p⟩
  · obtain ⟨_,_,l,v,b⟩ := pr.divide s bk p fr.closed fr.numbers mk q
    exact ⟨_,l,RunMove.unpack.mpr ⟨v,pr.vis,.inl ⟨_,_,_,fun t =>
      lock ⟨t.1,(pr.root p).mp t.2⟩,b⟩⟩⟩
  have marks : ∀ e p w l, y = Diagram e p w l → MarkedBy e l top := by
    rintro _ _ _ _ rfl
    exact scene_marked fr iy ly
  exact pr.hidden_split s bk mk.2.1 fr.closed fr.numbers free₀ tgt iy marks p q J o' r

theorem Projection.turn_step
    (inside : mem (Diagram e p₁ f' l₁) scene) (lab : Labelled (Diagram e p₁ f' l₁))
    (tgt : Framed y) (iy : mem y scene) (ly : Labelled y)
    (b : Bare e p₁ l₁ v)
    (q : BareMove o e p₁ f' l₁ v y ∨ Act J o r p₁ f' l₁ v y)
    (hidden : Hidden D p₀ p₁ i v) (o' : Obj A) :
    ∃ z, Project (RunMove J o r) scene g h top y z ∧ RunMove J o' r (Diagram d p₀ f l₀) z := by
  have marks : ∀ e p w l, y = Diagram e p w l → MarkedBy e l top := by
    rintro _ _ _ _ rfl
    exact scene_marked fr iy ly
  exact pr.hidden_turn s bk (scene_marked fr inside lab).2.1 fr.closed fr.numbers free₀
    tgt iy marks hidden b q J o' r

#print axioms Projection.turn_step
#print axioms Projection.split_step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
