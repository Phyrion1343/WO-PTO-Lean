import OneYTruth.WeakTR.PortLiteralSix

/-! A row of k+1 fives obtained by expanding the actual six-column word at the neighbouring five. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}


structure Fives (S : ZeroY.Expr) (a : ℕ) : Prop where
  pos : 0 < a
  ends : last S = 3+a
  gate : Seed.Chip S 3 1 1 0 0
  leaves : ∀ y, 3 < y → y ≤ last S → Seed.Chip S y 2 2 3 3

theorem CSeed.grow (e : CSeed S) (k : ℕ) :
    Inside S 3 ∧ Fives (expand S k) (k+1) := by
  have f : last S = 5 := by unfold last;rw [e.size]
  have h : Hit S 0 0 4 := by
    change BadAt _ 0 0 (last S) 4
    rw [f]
    exact ⟨e.leg,e.six.unit e.leg⟩
  have w := h.width k
  change (expand S k).values.length = last S+k*(last S-4) at w
  rw [f,show 5-4=1 by decide,Nat.mul_one] at w
  refine ⟨.inl ⟨_,_,by decide,h⟩,Nat.succ_pos _,by unfold last;omega,
    e.gate.keep (frozen S k) (by omega),?_⟩
  intro y u t
  have l : y-4 ≤ k := by unfold last at t;omega
  have d := Cold.profile h l (show 4 < last S by omega)
  have p : column h (y-4) 4 = y := by rw [Cold.move h le_rfl,f];omega
  rw [← p]
  refine Seed.Chip.of_top (d.1.trans e.five.ht) (d.2.trans e.five.top) ?_ ?_
  · rw [Cold.leg h l (by omega : 4 < last S) (.inr rfl) 0,show par S 0 4 = some 3 from e.five.bottom,Option.map_some,
      Cold.fixed h (by decide)]
  intro r a b
  rw [Cold.leg h l (by omega : 4 < last S) (.inr rfl) r,show par S r 4 = some 3 from e.five.inner _ a b,Option.map_some,
    Cold.fixed h (by decide)]

theorem Fives.heats (e : Fives S a) : Hot S 3 1 3 :=
  ⟨by decide,e.gate.ht,e.gate.top,e.leaves _ (by rw [e.ends];exact Nat.lt_add_of_pos_right e.pos) le_rfl⟩

end


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
