import OneYTruth.WeakTR.PortRightIndex

/-! The bottom parent map at the actual start agrees exactly, including the external parent b. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
theorem child_unique (r : Single (lookup p₀)) (h : Single D)
    (a : ChildOf D p₀ i x) (b : ChildOf D p₀ i y) : x = y := by
  rcases a with ⟨z,rfl⟩|⟨_,u,v⟩ <;> rcases b with ⟨z',rfl⟩|⟨_,u',v'⟩
  · rfl
  · exact (z _ u').elim
  · exact (z' _ u).elim
  obtain rfl := r u u'
  exact h v v'

theorem paired_base (p : Edges (length (M+1)) p₀) (t : AtStart A M i x) :
    ∃ y, ChildOf (AtStart A M) p₀ i y ∧ ∃ j, y = slot A j ∧
      ∃ iₐ, x = slot A iₐ ∧ iₐ < (Seed.F M).values.length ∧ Seed.par (Seed.F M) 0 iₐ = some j := by
  obtain ⟨j,k,rfl,rfl⟩ := t
  rcases Nat.eq_zero_or_pos j with rfl|nz
  · refine ⟨_,.inl ⟨?_,rfl⟩,_,rfl,_,rfl,old_point (i:=0) k,(Seed.packets (le_refl M)).1.bottom⟩
    rintro _ h
    obtain ⟨_,l,_,e,_⟩ := p.read.mp h
    have := slot_inj e
    omega
  have n : floorIndex j < length (M+1) := by unfold floorIndex; split <;> omega
  have e : parent A j = slot A (floorIndex j) := by unfold parent floorIndex; split <;> rfl
  refine ⟨slot A (7+floorIndex j),.inr ⟨_,p.get nz k,_,n,e,rfl⟩,_,rfl,_,rfl,old_point k,(first_packet k nz).bottom⟩
end

section
omit s [Nonempty R] [Nonempty O]
include ht₀
theorem start_bottom (p : Edges (length (M+1)) p₀) (t : AtStart A M i x) :
    Leg M A.raw.zero (zero A) x y ↔ ChildOf (AtStart A M) p₀ i y := by
  obtain ⟨_,c,_,rfl,_,rfl,k,ls⟩ := paired_base p t
  have l := init_leg ht₀ A (r:=0) k ls
  exact ⟨fun j => (j.unique ht₀ l).symm ▸ c,fun j =>
    (child_unique p.unique (AtStart.unique A M) c j) ▸ l⟩
end
#print axioms start_bottom

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
