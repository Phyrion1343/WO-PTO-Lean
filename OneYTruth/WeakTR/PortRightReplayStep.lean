import OneYTruth.WeakTR.PortRightReplay

/-! Transfer the suffix step with the exact work restriction into every arithmetic model. -/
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

theorem replay_inside (m : ℕ) (i j b q : N)
    (u : MatchTail A m i j (digit A 3) b)
    (d : B.test (stepIndex m) j q)
    (v : mem (slot A 4) (width ht₀ A m i))
    (r : A.raw.S ((widthNo ht₀ m).app q) = (widthNo ht₀ m).app j ∨
      B.test (withinIndex m) j (Script.Internal.plus ht₀ A (digit A 3) b)) :
    ∃ p, WorkStep ht₀ A m i p ∧ MatchTail A m p q (digit A 3) b := by
  suffices ∃ p, B.test (stepIndex m) i p ∧
      ((countNo ht₀ m).app p = A.raw.zero ∨ B.test (withinIndex m) i (digit A 3)) ∧
      MatchTail A m p q (digit A 3) b by
    obtain ⟨p,l,h,k⟩ := this
    exact ⟨p,⟨l,v,h⟩,k⟩
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let test₀ := ((V0.tailTest V1 (constAt A 3) V2 A m).imp ((V1.rel V3 (stepIndex m)).imp (((constAt A 4).lt (V0.use (widthNo ht₀ m))).imp (((((V3.use (widthNo ht₀ m)).succ A).eq (V1.use (widthNo ht₀ m))).or (V1.rel ((constAt A 3).call V2 (addNo ht₀) A) (withinIndex m))).imp (((V0.rel V4 (stepIndex m)).and ((((V4.use (countNo ht₀ m)).eq (nullAt A)).or (V0.rel (constAt A 3) (withinIndex m))).and (V4.tailTest V3 (constAt A 3) V2 A m))).ex 4)))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then b else if n = 3 then q else A.raw.zero
  refine test₀.send ht₀ ?_ τ u d ((SetTree.lt_num _ _ _).mp v) r
  intro σ a k l h
  rw [step_std] at k
  change Script.Child m (σ 1) (σ 3) at k
  change 4 < Script.width m (σ 0) at l
  change Script.width m (σ 3) + 1 = Script.width m (σ 1) ∨
    ACA.standard (withinIndex m) (σ 1) (3+(σ 2)) at h
  rw [within_std] at h
  change ∃ p, ACA.standard (stepIndex m) (σ 0) p ∧
    (Script.digit m p = 0 ∨ ACA.standard (withinIndex m) (σ 0) 3) ∧ Script.twins m p (σ 3) 3 (σ 2)
  rw [step_std,within_std]
  exact replay_work a k l h

#print axioms replay_inside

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
