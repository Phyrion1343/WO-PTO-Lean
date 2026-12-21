import OneYTruth.WeakTR.PortLiteralInside

/-! The splitting comparison with an actual shorter history as prefix. -/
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
theorem last_outside (m : ℕ) (i j p q r : N)
    (t₀ : MatchTail A m i j A.raw.zero ((widthNo ht₀ m).app p))
    (st : B.test (stepIndex m) j q) (st' : B.test (stepIndex m) j r)
    (l : (countNo ht₀ m).app q = A.raw.S ((countNo ht₀ m).app r))
    (a : B.test lessIndex A.raw.zero ((widthNo ht₀ m).app i))
    (z : Script.Internal.Pays A m i A.raw.zero A.raw.zero A.raw.zero) :
    FitsPanel A m r q A.raw.zero A.raw.zero ∧ ∃ v, B.test (stepIndex m) i v ∧
    (countNo ht₀ m).app v = A.raw.zero ∧
    MatchTail A m v q A.raw.zero ((widthNo ht₀ m).app r) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let test₀ := ((V0.tailTest V1 (nullAt A) (V2.use (widthNo ht₀ m)) A m).imp ((V1.rel V3 (stepIndex m)).imp ((V1.rel V4 (stepIndex m)).imp (((V3.use (countNo ht₀ m)).eq ((V4.use (countNo ht₀ m)).succ A)).imp (((nullAt A).lt (V0.use (widthNo ht₀ m))).imp ((V0.pays (nullAt A) (nullAt A) (nullAt A) A m).imp ((panelTerm V4 V3 (nullAt A) (nullAt A) A m).and (((V0.rel V5 (stepIndex m)).and (((V5.use (countNo ht₀ m)).eq (nullAt A)).and (V5.tailTest V3 (nullAt A) (V4.use (widthNo ht₀ m)) A m))).ex 5))))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then p else if n = 3 then q else if n = 4 then r else A.raw.zero
  refine test₀.send ht₀ ?_ τ t₀ st st' l a z
  intro σ t d f l a z
  rw [step_std] at d f ⊢
  exact split_move t d f l a z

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
