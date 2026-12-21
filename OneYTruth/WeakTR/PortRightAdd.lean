import OneYTruth.WeakTR.PortRightPath

/-! Finite ordinal addition and the addition operation of the arithmetic model. -/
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

noncomputable def addNo := build₂ ht₀ Primrec.nat_add

theorem add_start (x : N) : (addNo ht₀).eval A x A.raw.zero = x := by
  let V0 := variableAt B 0
  let test₀ := ((V0.call (nullAt A) (addNo ht₀) A).eq V0)
  let τ (n : ℕ) := x
  refine test₀.send ht₀ ?_ τ
  intro σ; rfl

theorem add_next (x y : N) :
    (addNo ht₀).eval A x (A.raw.S y) = A.raw.S ((addNo ht₀).eval A x y) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let test₀ := ((V0.call (V1.succ A) (addNo ht₀) A).eq ((V0.call V1 (addNo ht₀) A).succ A))
  let τ (n : ℕ) := if n = 0 then x else y
  refine test₀.send ht₀ ?_ τ
  intro σ; rfl

theorem add_diff (x y : N) (d : ¬ B.test lessIndex y x) :
    ∃ i, (addNo ht₀).eval A x i = y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((V1.lt V0).not.imp (((V0.call V2 (addNo ht₀) A).eq V1).ex 2))
  let τ (n : ℕ) := if n = 0 then x else if n = 1 then y else A.raw.zero
  refine test₀.send ht₀ ?_ τ d
  intro σ l
  change ¬(σ 1) < (σ 0) at l
  change ∃ i, (σ 0) + i = (σ 1)
  exact ⟨(σ 1)-(σ 0),by omega⟩

theorem interchange (x y z : N) :
    (addNo ht₀).eval A ((addNo ht₀).eval A x y) z =
    (addNo ht₀).eval A ((addNo ht₀).eval A x z) y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := (((V0.call V1 (addNo ht₀) A).call V2 (addNo ht₀) A).eq ((V0.call V2 (addNo ht₀) A).call V1 (addNo ht₀) A))
  let τ (n : ℕ) := if n = 0 then x else if n = 1 then y else z
  refine test₀.send ht₀ ?_ τ
  intro σ
  change (σ 0) + (σ 1) + (σ 2) = (σ 0) + (σ 2) + (σ 1)
  omega
#print axioms add_next
#print axioms add_diff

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
