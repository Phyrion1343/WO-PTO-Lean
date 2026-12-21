import OneYTruth.WeakTR.PortPacketTiles

/-! Common map for positive cuts, heat cuts and tail splits. -/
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
variable (cpy : SameCopy p₀ l₀ x u g h e p₁ l₁)
include cpy

omit [Nonempty R] in
theorem intact_copy (single : Single (lookup l₀)) (cut : ¬Span r z x) (end₀ : mem z u)
    (owner : Image g k r v) : Intact (Image g k) p₀ l₀ p₁ l₁ r z := by
  refine ⟨fun l h => later_tile s sm owner l (h.up sm.ord end₀),
    fun p q => (tile_before sm p q).mp,fun p q => tile_next sm p q,?_,?_⟩
  · intro i j a b p q n m
    exact same_edge s sm cpy p q (by rintro rfl; exact cut n) m
  intro i v k p n m
  exact same_label s sm cpy single p (by rintro rfl; exact cut n) m

def ParentSource (p g h u v w : Obj A) :=
  (∃ k i j, Image g k i v ∧ lookup p i j ∧ Image h k j w) ∨
    (∃ k j, lookup p u j ∧ Image g k j w)

omit [Nonempty R] in
theorem parent_source (edge : lookup p₁ v w) : ParentSource p₀ g h u v w := by
  rcases cpy with ⟨_,b,_⟩|⟨b,_⟩
  · rw [Encodes.eq b] at edge
    exact .inl edge
  rw [Encodes.eq b] at edge
  obtain ⟨k,i,t,⟨_,_,p,q⟩|⟨_,_,_,_,p,q⟩⟩ := edge
  · exact .inl ⟨_,_,_,t,p,sm.origin s q⟩
  exact .inr ⟨_,_,p,q⟩

omit cpy in
omit [Nonempty R] in
theorem copy_inside (cut : ¬Span r z x) (n : Span r z j) (t : Image g k z w)
    (p : Image g k j v) (q : Image h k' j v) (l : mem j i) (m : Le i z)
    (y : Image g k' i r₁) : Le r₁ w := by
  have oz := member_ord sm.ord (sm.coordinates t).2.1
  have oi := m.ord oz
  have oj := member_ord oi l
  rcases SetTree.Build.compare _ _ (member_ord sm.ord sm.first) oj with b|b|b
  · obtain rfl := (sm.block_unique (sm.origin s p) (.inl b) q (.inl b)).1
    exact m.elim (fun l => .inl ((tile_before sm y t).mp l))
      (fun eq => .inr (sm.pos.domain.single y (eq.symm ▸ t)))
  · obtain rfl := (sm.block_unique (sm.origin s p) (.inr b) q (.inr b)).1
    exact m.elim (fun l => .inl ((tile_before sm y t).mp l))
      (fun eq => .inr (sm.pos.domain.single y (eq.symm ▸ t)))
  have zx : mem z x := by
    rcases SetTree.Build.compare _ _ oz (member_ord sm.ord sm.first) with h|h|h
    · exact h
    · exact (cut ⟨(member_ord sm.ord sm.first).1 _ b _ n.1,.inr h.symm⟩).elim
    exact (cut ⟨(member_ord sm.ord sm.first).1 _ b _ n.1,.inl h⟩).elim
  have f := sm.single k (sm.origin s t) (sm.fixed (sm.coordinates t).1 zx)
  have f' := sm.single k' (sm.origin s y) (sm.fixed (sm.coordinates y).1 (m.up
    (member_ord sm.ord sm.first) zx))
  rwa [f,f']

#print axioms copy_inside

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
