import OneYTruth.WeakTR.PortRightOnto

/-! Transfer of the copy coordinates to the internal finite ordinals. -/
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

noncomputable def count (A : Numbers B) (m : ℕ) (ι : N) := num A ((countNo ht₀ m).app ι)

def CopyTo (M : ℕ) (ι : N) (k i v : Obj A) :=
  ∃ b j, num A b = k ∧ num A j = i ∧ num A (moveTo ht₀ A M ι b j) = v

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
theorem le_num (A : Numbers B) (i j : N) :
    Le (num A i) (num A j) ↔ ¬B.test lessIndex j i := by
  rw [← SetTree.lt_num A j i]
  constructor
  · exact fun h => opposite (numeral_ord _ _) h
  intro h
  rcases SetTree.Build.compare _ _ (numeral_ord A i) (numeral_ord A j) with l|l|l
  · exact .inl l
  · exact .inr l
  exact (h l).elim

theorem valid_tile (A : Numbers B) (x u c b i : N) :
    Tile (num A x) (num A u) (num A c) (pair (num A b) (num A i)) ↔ Valid A x u c b i := by
  rw [tile_iff,le_num,SetTree.lt_num,le_num]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    or_congr ⟨fun e => SetTree.injective A e,congrArg (num A)⟩ Iff.rfl

theorem num_before (A : Numbers B) (b i a v : N) :
    Precedes (pair (num A b) (num A i)) (pair (num A a) (num A v)) ↔
      B.test lessIndex b a ∨ b = a ∧ B.test lessIndex i v := by
  rw [pair_before,lowers,SetTree.lt_num,SetTree.lt_num]
  exact or_congr Iff.rfl (and_congr ⟨fun e => SetTree.injective A e,congrArg (num A)⟩ Iff.rfl)
end

omit s [Nonempty R] [Nonempty O] in
theorem copy_single (M : ℕ) (ι : N) (k : Obj A) : Single (CopyTo ht₀ M ι k) := by
  rintro _ _ _ ⟨_,_,rfl,rfl,rfl⟩ ⟨_,_,e,l,rfl⟩
  obtain rfl := SetTree.injective A e
  obtain rfl := SetTree.injective A l
  rfl

#print axioms valid_tile

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
