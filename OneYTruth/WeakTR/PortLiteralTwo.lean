import OneYTruth.WeakTR.PortLiteralLedger

/-! Simultaneously transfer the number of old threes and the successor's copy count, with no standardness assumption on either. -/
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

theorem two_choices {v : ℕ} (m : ℕ) (i q k : N) (seed : CSeed (Script.expr m v))
    (cl : B.test (cleanIndex m) i (A.raw.S k)) (e : (widthNo ht₀ m).app i = A.raw.S k)
    (l : B.test lessIndex A.raw.zero k) (d : B.test (stepIndex m) i q)
    (u : B.test lessIndex A.raw.zero ((countNo ht₀ m).app q)) :
    ∃ b c, RawWork ht₀ A m (atNum A v) b ∧ RawWork ht₀ A m b c ∧ Synced A m q c k := by
  let x := constAt A v
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let test₀ := ((V0.rel (V2.succ A) (cleanIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V2.succ A)).imp (((nullAt A).lt V2).imp ((V0.rel V1 (stepIndex m)).imp (((nullAt A).lt (V1.use (countNo ht₀ m))).imp (((((x.rel V3 (stepIndex m)).and (((constAt A 4).lt (x.use (widthNo ht₀ m))).and (((V3.use (countNo ht₀ m)).eq (nullAt A)).or (x.rel (constAt A 3) (withinIndex m))))).and (((V3.rel V4 (stepIndex m)).and (((constAt A 4).lt (V3.use (widthNo ht₀ m))).and (((V4.use (countNo ht₀ m)).eq (nullAt A)).or (V3.rel (constAt A 3) (withinIndex m))))).and (syncTerm V1 V4 V2 A m))).ex 4).ex 3))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then q else if n = 2 then k else if n = 3 then A.raw.zero else A.raw.zero
  refine test₀.send ht₀ ?_ τ cl e l d u
  intro σ a w l p n
  rw [step_std] at p
  rw [clean_std] at a
  rw [step_std,within_std]
  exact grow_twice seed (clean_iff.mp a).1 w l p n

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
