import OneYTruth.WeakTR.PortTreeChildren

/-! The copied root is cheaper and each proper descendant keeps its price. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
    (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include src mk₀ tgt mk₁
variable (sm : AddressMap x d a b g e h) (ed : SiblingEdges p₀ g h p₁)
variable (lab : SiblingData l₀ g x m e l₁)
include sm ed lab

theorem Plan.copy_equal (pl : Plan c ht V₀ T) (t : Image h k i v) (l : mem x i)
    (p : V₀ d p₀ l₀ i y) (q : V₀ e p₁ l₁ v z) : y = z := by
  induction ht using Nat.strong_induction_on generalizing V₀ T i v y z with
  | h n ih =>
    refine pl.equal s src mk₀ tgt mk₁ (image_children s sm ed src t (.inl l)) ?_ ?_ p q
    · intro n' U a' eq prev j w u b r edge o o'
      subst n
      have nj := ((sm.eq _ _ _).mp r).2.1
      exact ih n' (Nat.lt_succ_self _) prev r ((member_ord sm.ord nj).1 _ (src.tree.back nj edge) _ l) o o'
    rintro _ _ ⟨_,r⟩ u
    rcases lab.at_tile s sm t src.data.single r with ⟨_,a⟩|⟨rfl,_⟩
    · exact MarkAt.unique tgt.data.single ⟨_,a⟩ u
    exact (SetTree.irrefl _ l).elim

theorem Plan.copy_less (pl : Plan c ht V₀ T) (t : Image h k x v)
    (mu : MarkAt l₀ x m) (p : V₀ d p₀ l₀ x y) (q : V₀ e p₁ l₁ v z) : mem z y := by
  refine pl.cheaper s src mk₀ tgt mk₁ (image_children s sm ed src t (.inr rfl)) ?_ ?_ p q
  · intro n U a' _ prev j w u b r edge o o'
    exact prev.copy_equal s src mk₀ tgt mk₁ sm ed lab r
      (src.tree.back ((sm.eq _ _ _).mp r).2.1 edge) o o'
  intro a' b' r u
  obtain rfl := MarkAt.unique src.data.single mu r
  obtain ⟨_,r⟩ := r
  rcases lab.at_tile s sm t src.data.single r with ⟨ne,_⟩|⟨_,_,l,w⟩
  · exact (ne rfl).elim
  exact MarkAt.unique tgt.data.single ⟨_,w⟩ u ▸ l

#print axioms Plan.copy_less

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
