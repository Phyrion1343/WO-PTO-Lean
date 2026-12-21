import OneYTruth.WeakTR.PortTreeOrder

/-! All children of a copied node occur in its own block. -/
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

variable (sm : AddressMap x d a b g e h) (ed : SiblingEdges p₀ g h p₁)

include sm

theorem image_strict (t : Image h k i v) (u : Image h k j w) : mem i j ↔ mem v w := by
  refine ⟨sm.increasing s t u,fun lt => ?_⟩
  rcases SetTree.Build.compare _ _ (member_ord sm.ord ((sm.eq _ _ _).mp t).2.1)
      (member_ord sm.ord ((sm.eq _ _ _).mp u).2.1) with l|rfl|r
  · exact l
  · exact (SetTree.irrefl _ ((sm.single _ t u) ▸ lt)).elim
  exact (opposite (member_ord (sm.pos.ordinal sm.order) (sm.bound s t))
    (.inl (sm.increasing s u t r)) lt).elim

variable (src : Frame d p₀ f l₀)
include ed src

omit [Nonempty R] in
theorem image_parent (t : Image h k i v) (u : Image h k j w) :
    lookup p₀ j i ↔ lookup p₁ w v := by
  rw [Encodes.eq ed,sibling_iff s src sm u]
  constructor
  · exact fun a => ⟨_,a,t⟩
  rintro ⟨_,p,r⟩
  obtain rfl := sm.origin_eq s t r
  exact p

theorem image_children (t : Image h k i v) (l : Le x i) :
    Correspond (Image h k) d p₀ i e p₁ v := by
  refine ⟨image_low s h k,fun u => ⟨((sm.eq _ _ _).mp u).2.1,sm.bound s u⟩,
    fun p q => image_strict s sm p q,fun n _ => sm.full ((sm.eq _ _ _).mp t).1 n,
    ?_,fun u => image_parent s sm ed src t u⟩
  intro w n p
  obtain ⟨k',j,_,_,u⟩ := sm.all s n
  rw [Encodes.eq ed,sibling_iff s src sm u] at p
  obtain ⟨_,_,r⟩ := p
  obtain rfl := sm.origin_eq s t r
  obtain rfl := (sm.block_unique t l r l).1
  exact ⟨j,u⟩

#print axioms image_children

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
