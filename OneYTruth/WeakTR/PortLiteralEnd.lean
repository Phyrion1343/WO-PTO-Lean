import OneYTruth.WeakTR.PortLiteralTwin

/-! Removal of the last singleton and replay of a full signature. -/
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

open Numeric PairPTO PairPTO.Native
section
omit s [Nonempty R] [Nonempty O]
variable (A : Numbers B)
set_option maxHeartbeats 3600000
theorem lone_end (m : ℕ) (i j p q : N)
    (t₀ : MatchTail A m i j A.raw.zero ((widthNo ht₀ m).app p))
    (d : FitsPanel A m p j A.raw.zero A.raw.zero)
    (l : (widthNo ht₀ m).app i = digit A 1)
    (u : (heightNo ht₀ m).eval A i A.raw.zero = A.raw.zero)
    (st : B.test (stepIndex m) j q) : MatchTail A m p q A.raw.zero A.raw.zero := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((V0.tailTest V1 (nullAt A) (V2.use (widthNo ht₀ m)) A m).imp ((panelTerm V2 V1 (nullAt A) (nullAt A) A m).imp (((V0.use (widthNo ht₀ m)).eq (constAt A 1)).imp (((V0.call (nullAt A) (heightNo ht₀ m) A).eq (nullAt A)).imp ((V1.rel V3 (stepIndex m)).imp (V2.tailTest V3 (nullAt A) (nullAt A) A m))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then p else q
  refine test₀.send ht₀ ?_ τ t₀ d l u st
  intro σ h d l u st
  rw [step_std] at st
  exact lone_block h d l u st

include ht₀ in
theorem same_replay (m : ℕ) (i j q : N) (h : MatchTail A m i j A.raw.zero A.raw.zero)
    (st : B.test (stepIndex m) j q) :
    ∃ v, B.test (stepIndex m) i v ∧ MatchTail A m v q A.raw.zero A.raw.zero := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((V0.tailTest V1 (nullAt A) (nullAt A) A m).imp ((V1.rel V2 (stepIndex m)).imp (((V0.rel V3 (stepIndex m)).and (V3.tailTest V2 (nullAt A) (nullAt A) A m)).ex 3)))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then q else A.raw.zero
  refine test₀.send ht₀ ?_ τ h st
  intro σ t st
  rw [step_std] at st ⊢
  exact full_replay t st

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
