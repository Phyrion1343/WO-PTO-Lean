import OneYTruth.WeakTR.PortRightContinue

/-! At a nonempty active mark the only alternatives are an inner step and the host's real bottom payment. -/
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

include ht₀ in
theorem basin_cases (m : ℕ) (j x a : N)
    (v : HasBasin A m j x a ((widthNo ht₀ m).app j))
    (l : B.test lessIndex a ((widthNo ht₀ m).app j)) :
    B.test (withinIndex m) j a ∨ Script.Internal.Pays A m j A.raw.zero A.raw.zero x := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((basinTerm V0 V1 V2 (V0.use (widthNo ht₀ m)) A m).imp ((V2.lt (V0.use (widthNo ht₀ m))).imp ((V0.rel V2 (withinIndex m)).or (V0.pays (nullAt A) (nullAt A) V1 A m))))
  let τ (n : ℕ) := if n = 0 then j else if n = 1 then x else a
  refine test₀.send ht₀ ?_ τ v l
  intro σ h g
  rw [within_std]
  exact active_cases h g

theorem basin_inside (m : ℕ) (j x a q : N)
    (v : HasBasin A m j x a ((widthNo ht₀ m).app j))
    (st : B.test (stepIndex m) j q)
    (k : InnerStep ht₀ A m j q a) :
    HasBasin A m q x a ((widthNo ht₀ m).app q) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((basinTerm V0 V1 V2 (V0.use (widthNo ht₀ m)) A m).imp ((V0.rel V3 (stepIndex m)).imp (((V2.lt (V0.use (widthNo ht₀ m))).and ((((V3.use (widthNo ht₀ m)).succ A).eq (V0.use (widthNo ht₀ m))).or (V0.rel V2 (withinIndex m)))).imp (basinTerm V3 V1 V2 (V3.use (widthNo ht₀ m)) A m))))
  let τ (n : ℕ) := if n = 0 then j else if n = 1 then x else if n = 2 then a else q
  refine test₀.send ht₀ ?_ τ v st k
  intro σ h e r
  rw [step_std] at e
  change (σ 2) < Script.width m (σ 0) ∧
    (Script.width m (σ 3) + 1 = Script.width m (σ 0) ∨ ACA.standard (withinIndex m) (σ 0) (σ 2)) at r
  rw [within_std] at r
  exact active_step h r.1 e r.2

#print axioms basin_cases
#print axioms basin_inside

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
