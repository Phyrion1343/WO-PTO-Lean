import OneYTruth.WeakTR.PortRightPeel

/-! Deletion before splitting the host. The same shortened word supplies every copy. -/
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

theorem spend_zero (m : ℕ) (i j x b u p : N)
    (z : HasBasin A m j x (Script.Internal.plus ht₀ A (digit A 3) b) ((widthNo ht₀ m).app j))
    (r : FitsPanel A m i j (digit A 3) b)
    (e : Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b = (widthNo ht₀ m).app j)
    (l : B.test lessIndex (Script.Internal.plus ht₀ A (digit A 3) b) u)
    (d : (widthNo ht₀ m).app j = A.raw.S u)
    (st : B.test (stepIndex m) i p) (cnt : (countNo ht₀ m).app p = A.raw.zero) :
    HasBasin A m j x (Script.Internal.plus ht₀ A (digit A 3) b) u ∧
    FitsPanel A m p j (digit A 3) b ∧ Script.Internal.plus ht₀ A ((widthNo ht₀ m).app p) b = u := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let test₀ := ((basinTerm V1 V2 ((constAt A 3).call V3 (addNo ht₀) A) (V1.use (widthNo ht₀ m)) A m).imp ((panelTerm V0 V1 (constAt A 3) V3 A m).imp ((((V0.use (widthNo ht₀ m)).call V3 (addNo ht₀) A).eq (V1.use (widthNo ht₀ m))).imp ((((constAt A 3).call V3 (addNo ht₀) A).lt V4).imp (((V1.use (widthNo ht₀ m)).eq (V4.succ A)).imp ((V0.rel V5 (stepIndex m)).imp (((V5.use (countNo ht₀ m)).eq (nullAt A)).imp ((basinTerm V1 V2 ((constAt A 3).call V3 (addNo ht₀) A) V4 A m).and ((panelTerm V5 V1 (constAt A 3) V3 A m).and (((V5.use (widthNo ht₀ m)).call V3 (addNo ht₀) A).eq V4))))))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then x else if n = 3 then b else if n = 4 then u else p
  refine test₀.send ht₀ ?_ τ z r e l d st cnt
  intro σ g v e l d q f
  rw [step_std] at q
  change Script.width m (σ 0) + (σ 3) = Script.width m (σ 1) at e
  change 3+(σ 3) < (σ 4) at l
  change Script.width m (σ 1) = (σ 4)+1 at d
  change panelCheck m (σ 0) (σ 1) 3 (σ 3) at v
  obtain ⟨a,t⟩ := shorter_panel (p:=(σ 5)) v (by omega) q f
  refine ⟨peel_string g l.le d,a,?_⟩
  change Script.width m (σ 5) + (σ 3) = (σ 4)
  omega

#print axioms spend_zero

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
