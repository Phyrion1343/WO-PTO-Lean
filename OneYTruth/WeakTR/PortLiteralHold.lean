import OneYTruth.WeakTR.PortLiteralBare

/-! Transfer the upper summand and its boundary case together. -/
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
theorem high_gate (m : ℕ) (i : N)
    (h : B.test (highIndex m) i A.raw.zero)
    (l : B.test lessIndex (digit A 3) ((widthNo ht₀ m).app i)) :
    B.test lessIndex A.raw.zero ((widthNo ht₀ m).app i) ∧
      (B.test (withinIndex m) i (digit A 3) ∨ Script.Internal.Pays A m i A.raw.zero A.raw.zero A.raw.zero) := by
  let V0 := variableAt B 0
  let test₀ := ((V0.rel (nullAt A) (highIndex m)).imp (((constAt A 3).lt (V0.use (widthNo ht₀ m))).imp (((nullAt A).lt (V0.use (widthNo ht₀ m))).and ((V0.rel (constAt A 3) (withinIndex m)).or (V0.pays (nullAt A) (nullAt A) (nullAt A) A m)))))
  let τ (n : ℕ) := i
  refine test₀.send ht₀ ?_ τ h l
  intro σ h l
  rw [high_std] at h
  rw [within_std]
  exact ⟨(Nat.zero_le _).trans_lt l,active_cases h.1 l⟩

theorem high_stays (m : ℕ) (i q : N)
    (h : B.test (highIndex m) i A.raw.zero)
    (l : B.test lessIndex (digit A 3) ((widthNo ht₀ m).app i))
    (p : B.test (stepIndex m) i q)
    (d : (countNo ht₀ m).app q = A.raw.zero ∨ B.test (withinIndex m) i (digit A 3)) :
    B.test (highIndex m) q A.raw.zero ∧ ((widthNo ht₀ m).app q = digit A 3 ∨
      B.test lessIndex (digit A 3) ((widthNo ht₀ m).app q) ∧
      B.test lessIndex (digit A 4) ((widthNo ht₀ m).app i)) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let test₀ := ((V0.rel (nullAt A) (highIndex m)).imp (((constAt A 3).lt (V0.use (widthNo ht₀ m))).imp ((V0.rel V1 (stepIndex m)).imp ((((V1.use (countNo ht₀ m)).eq (nullAt A)).or (V0.rel (constAt A 3) (withinIndex m))).imp ((V1.rel (nullAt A) (highIndex m)).and (((V1.use (widthNo ht₀ m)).eq (constAt A 3)).or (((constAt A 3).lt (V1.use (widthNo ht₀ m))).and ((constAt A 4).lt (V0.use (widthNo ht₀ m))))))))))
  let τ (n : ℕ) := if n = 0 then i else q
  refine test₀.send ht₀ ?_ τ h l p d
  intro σ h l p d
  rw [high_std] at h ⊢
  rw [step_std] at p
  rw [within_std] at d
  exact upper_step h l p d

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
