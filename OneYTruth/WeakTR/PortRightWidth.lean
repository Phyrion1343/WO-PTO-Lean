import OneYTruth.WeakTR.PortRightGate

/-! The shape of the original prefix after an arbitrary genuine payment, including count zero. -/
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

theorem remaining (m : ℕ) (ι j k r x u : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (pay : Script.Internal.Pays A m ι k r x) :
    B.test lessIndex x u ∧ ¬ B.test lessIndex ((widthNo ht₀ m).app j) u ∧
    ((countNo ht₀ m).app j = A.raw.zero → (widthNo ht₀ m).app j = u) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V5.succ A)).imp ((V0.pays V2 V3 V4 A m).imp ((V4.lt V5).and (((V1.use (widthNo ht₀ m)).lt V5).not.and (((V1.use (countNo ht₀ m)).eq (nullAt A)).imp ((V1.use (widthNo ht₀ m)).eq V5)))))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then k else if n = 3 then r else if n = 4 then x else u
  refine test₀.send ht₀ ?_ τ st wd pay
  intro σ e n p
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 5)+1 at n
  change Script.atRoot m (σ 0) = some ((σ 2),(σ 3),(σ 4)) at p
  change (σ 4) < (σ 5) ∧ ¬ Script.width m (σ 1) < (σ 5) ∧ (Script.digit m (σ 1) = 0 → Script.width m (σ 1) = (σ 5))
  obtain ⟨l,a⟩ := child_shape e n p
  rw [a]
  exact ⟨l,by omega,fun h => by rw [h,zero_mul,add_zero]⟩

include ht₀ in
theorem payment_unique (m : ℕ) (ι k r x l b y : N)
    (p : Script.Internal.Pays A m ι k r x) (q : Script.Internal.Pays A m ι l b y) :
    k = l ∧ r = b ∧ x = y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let V6 := variableAt B 6
  let test₀ := ((V0.pays V1 V2 V3 A m).imp ((V0.pays V4 V5 V6 A m).imp ((V1.eq V4).and ((V2.eq V5).and (V3.eq V6)))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then k else if n = 2 then r else if n = 3 then x else if n = 4 then l else if n = 5 then b else y
  refine test₀.send ht₀ ?_ τ p q
  intro σ a b
  exact by simpa only [Prod.mk.injEq] using Option.some.inj (a.symm.trans b)
#print axioms remaining
#print axioms payment_unique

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
