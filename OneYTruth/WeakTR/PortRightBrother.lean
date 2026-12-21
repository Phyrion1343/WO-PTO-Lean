import OneYTruth.WeakTR.PortRightRepeat

/-! Sibling repetition keeps the old bottom parent at the cut, including when that parent is external. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rep : Repetition ht₀ M ι₀ ι₁ D d p₀ f l₀ x x' u' c b g e h b' g' e' h')
include rep

theorem Repetition.bottom (ed : SiblingEdges p₀ g h p₂) (t : Twin D g g' i v) :
    Leg M ι₁ (zero A) v w ↔ ChildOf (Twin D g g') p₂ i w := by
  have all := Twin.all rep.sm rep.lg rep.win
  obtain ⟨k,j,z,p,q,d₀⟩ := t
  have r := rep.sm.origin s p
  have a := rep.actual s q
  obtain ⟨l,m,_⟩ := rep.lg.coordinates q
  have same (y) : lookup p₂ i y ↔ ∃ b, lookup p₀ j b ∧ Image h k b y := by
    rw [Encodes.eq ed,sibling_iff s rep.src.frm rep.sm r]
  have root : RootAt p₂ i ↔ RootAt p₀ j := by
    constructor
    · intro h b z
      obtain ⟨_,u⟩ := rep.sm.full l (rep.src.frm.tree.inside _ _ (rep.src.ends d₀).1 z)
      exact h _ ((same _).mpr ⟨_,z,u⟩)
    intro h b z
    obtain ⟨_,u,_⟩ := (same _).mp z
    exact h _ u
  have goes : ∀ y, ChildOf (Twin D g g') p₂ i y → Leg M ι₁ (zero A) v y := by
    rintro y (⟨u,rfl⟩|⟨b,g₀,d₁⟩)
    · exact rep.mv.ordinary_leg a (rep.base_copy l) l m (.inr (.inl (.inr rfl)))
        ((rep.src.bottom d₀).mpr (.inl ⟨root.mp u,rfl⟩))
    obtain ⟨_,e,t⟩ := (same _).mp g₀
    obtain ⟨_,u⟩ := rep.win.all _ ((rep.sm.eq _ _ _).mp t).2.1
    have v := Twin.forward s rep.sm rep.lg rep.win u t d₁
    exact rep.mv.ordinary_leg a ((rep.mv.render s rep.lg).2 _ _ _ v) l m (.inr (.inl (.inr rfl)))
      ((rep.src.bottom d₀).mpr (.inr ⟨_,e,u⟩))
  refine ⟨?_,goes _⟩
  intro b
  have t : ∃ w, ChildOf (Twin D g g') p₂ i w := by
    by_cases o : ∃ y, lookup p₂ i y
    · obtain ⟨_,u⟩ := o
      obtain ⟨_,_,q⟩ := (same _).mp u
      obtain ⟨_,h⟩ := all _ (rep.sm.bound s q)
      exact ⟨_,.inr ⟨_,u,h⟩⟩
    exact ⟨_,.inl ⟨fun _ m => o ⟨_,m⟩,rfl⟩⟩
  obtain ⟨_,h⟩ := t
  rwa [b.unique ht₀ (goes _ h)]
#print axioms Repetition.bottom

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
