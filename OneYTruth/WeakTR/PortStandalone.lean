import OneYTruth.WeakTR.PortInScene
import OneYTruth.WeakTR.PortSuffix

/-! An internal copy with only renamed addresses can be read back inside the same closed scene. -/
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


variable (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
include cl nums

theorem Frame.standalone (h : Frame d p₀ f l₀)
    (q : Frame e p₁ f' l₁) (in₁ : mem (Diagram e p₁ f' l₁) scene)
    (v : ∀ i j, D i j → mem i d ∧ mem j e)
    (on₀ : ∀ i, mem i d → ∃ j, D i j)
    (data₀ : ∀ i j z, D i j → lookup l₀ i z → lookup l₁ j z)
    (word₀ : ∀ i j w z, D i j → lookup f i w → lookup f' j z → Transport Eq D w z) :
    mem (Diagram d p₀ f l₀) scene := by
  obtain ⟨_,_,n,m⟩ := state_data cl in₁
  refine cl.pair (number_mem cl nums h.size) (cl.pair (h.parents_in_scene s cl nums)
    (cl.pair (h.full.in_scene s cl nums h.size ?_) (h.data.in_scene s cl nums h.size ?_)))
  · intro i w x
    obtain ⟨j,c⟩ := on₀ i (h.full.domain x)
    obtain ⟨z,y⟩ := q.word (v i j c).2
    obtain ⟨_,_,w₀⟩ := h.words.2 _ _ x
    refine in_reverse cl (in_graph cl n y).2 w₀
      (fun a b k => cl.trans _ (number_mem cl nums h.size) _ (v a b k).1)
      (word₀ i j w z c x y) ?_
    intro a b k r
    have l : Link f b i k := ⟨_,x,_,_,r,(w₀.limits r).2.1,.inr rfl⟩
    exact on₀ k (h.tree.ord.1 _ (h.full.domain x) _ (h.prior _ _ _ l).2)
  intro i z x
  obtain ⟨j,c⟩ := on₀ i (h.data.domain x)
  exact (in_graph cl m (data₀ i j z c x)).2

#print axioms Frame.standalone

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
