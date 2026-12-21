import OneYTruth.WeakTR.PortPacketIntact

/-! Adjacent old columns within an actual copy are still adjacent. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

variable {r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : Obj A}
variable (sm : AddressMap x u a b g e h)
include sm

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem tile_next (p : Image g k i v) (q : Image g k j w) (n : Register.Later i j) :
    Register.Later v w := by
  have m := (sm.lt p q).mpr (.inr ⟨rfl,n.1⟩)
  refine ⟨m,?_⟩
  intro y l
  have ow := member_ord (sm.pos.ordinal sm.order) ((sm.pos.onto _).mpr ⟨_,q⟩)
  rcases SetTree.Build.compare _ _ (member_ord ow l) (member_ord ow m) with t|t|t
  · exact .inl t
  · exact .inr t
  obtain ⟨_,_,r,z⟩ := sm.between p q t l
  exact (opposite (member_ord sm.ord (sm.coordinates p).2.1) (n.2 _ z) r).elim

theorem tile_before (p : Image g k i v) (q : Image g k j w) :
    mem i j ↔ mem v w :=
  ⟨fun l => (sm.lt p q).mpr (.inr ⟨rfl,l⟩),
    fun m => ((sm.lt p q).mp m |>.resolve_left (SetTree.irrefl _)).2⟩
end

omit [Nonempty R] in
theorem later_tile (p : Image g k r v) (l : Le r i) (n : mem i u) :
    ∃ w, Image g k i w := by
  obtain ⟨t,_,q⟩ := sm.coordinates p
  obtain ⟨w,y⟩ := sm.full t n
  exact ⟨w,sm.tile s y (q.imp_right (fun h => h.chain l (member_ord sm.ord n)))⟩

def SameCopy (p l x u g h e q t : Obj A) :=
  (∃ m, SiblingEdges p g h q ∧ SiblingData l g x m e t) ∨
    (Forest.Edges p g x u q ∧ Labels l g e t)

variable (cpy : SameCopy p₀ l₀ x u g h e p₁ l₁)
include cpy

omit [Nonempty R] in
theorem same_edge (p : Image g k i v) (q : Image g k j w)
    (ne : i ≠ x) (l : lookup p₀ i j) : lookup p₁ v w := by
  rcases cpy with ⟨_,b,_⟩|⟨b,_⟩
  · rw [Encodes.eq b]
    exact ⟨_,_,_,p,l,sm.origin s q⟩
  rw [Encodes.eq b]
  exact ⟨_,_,p,.inl ⟨.inr ne,_,l,q⟩⟩

omit [Nonempty R] in
theorem same_label (q : Single (lookup l₀)) (p : Image g k i v) (ne : i ≠ x)
    (t : lookup l₀ i (pair y z)) : lookup l₁ v (pair y z) := by
  rcases cpy with ⟨_,_,l⟩|⟨_,l⟩
  · exact ((l.at_tile s sm (sm.origin s p) q t).resolve_right (fun h => ne h.1)).2
  exact (label_at sm l p).mpr t

#print axioms same_label

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
