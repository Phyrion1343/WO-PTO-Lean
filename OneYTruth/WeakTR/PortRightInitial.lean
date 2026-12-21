import OneYTruth.WeakTR.PortRightReading

/-! Section 7.1, initial state. All positions from q onwards are visible and initially unmarked. -/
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

omit [Nonempty R] in
theorem start_matches (p : UnitPacket A M p₀ f l₀) :
    Matches ht₀ M A.raw.zero (AtStart A M) (slot A (length (M+1))) p₀ f l₀ := by
  obtain ⟨_,_,_,u,v⟩ := p
  refine ⟨v.frame s,AtStart.unique _ _,?_,?_,fun l r => l.order r,
    fun t => start_bottom ht₀ v.parent t,fun t => start_read ht₀ v u t⟩
  · rintro _ _ ⟨j,n,rfl,rfl⟩
    rw [width_initial]
    exact ⟨(slot_lt _ _ _).mpr n,(Local.Diagram.slot_le _ _ _).mpr (by omega),
      (slot_lt _ _ _).mpr (by omega)⟩
  intro i h
  obtain ⟨j,n,rfl⟩ := (below_slot _ _ _).mp h
  exact ⟨_,_,n,rfl,rfl⟩

omit s [Nonempty R] [Nonempty O] in
theorem start_full (A : Numbers B) (M : ℕ) (x : Obj A) :
    (∃ i, AtStart A M i x) ↔ Le (slot A 7) x ∧ mem x (width ht₀ A M A.raw.zero) := by
  rw [width_initial]
  constructor
  · rintro ⟨_,j,n,_,rfl⟩
    exact ⟨(Local.Diagram.slot_le _ _ _).mpr (by omega),(slot_lt _ _ _).mpr (by omega)⟩
  rintro ⟨l,u⟩
  obtain ⟨j,n,rfl⟩ := (below_slot _ _ _).mp u
  have t : 7 ≤ j := (Local.Diagram.slot_le _ _ _).mp l
  exact ⟨_,j-7,by omega,rfl,congrArg (slot A) (by omega)⟩

theorem start_game (A : Numbers B) (M : ℕ) :
    ∃ p f l, Matches ht₀ M A.raw.zero (AtStart A M) (slot A (length (M+1))) p f l ∧
      (∀ i, mem i (slot A (length (M+1))) → MarkAt l i (zero A)) ∧
      ¬Bad RightMove (Diagram (slot A (length (M+1))) p f l) := by
  obtain ⟨p,f,l,u⟩ := unit_packet s A M
  refine ⟨_,_,_,start_matches s ht₀ u,?_,u.start.terminates s⟩
  obtain ⟨_,_,_,_,v⟩ := u
  exact fun _ h => v.empty h

#print axioms start_game

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
