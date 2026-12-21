import OneYTruth.WeakTR.PortRightBlockCost

/-! A zero-offset copy of the working part can replay every further work step. -/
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
theorem twin_zero (m : ℕ) (i j q : N)
    (p : MatchTail A m i j (digit A 3) A.raw.zero)
    (d : WorkStep ht₀ A m j q) :
    ∃ v, WorkStep ht₀ A m i v ∧ MatchTail A m v q (digit A 3) A.raw.zero := by
  have e := (tail_panel ht₀ A _ _ _ _ _ p).2
  change (addNo ht₀).eval A _ _ = _ at e
  rw [add_start] at e
  refine replay_inside ht₀ A _ _ _ _ _ p d.1 ?_ ?_
  · unfold width
    rw [e]
    exact d.2.1
  rcases d.2.2 with z|h
  · left
    have st := d.1
    let V0 := variableAt B 0
    let V1 := variableAt B 1
    let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V1.use (countNo ht₀ m)).eq (nullAt A)).imp (((V1.use (widthNo ht₀ m)).succ A).eq (V0.use (widthNo ht₀ m)))))
    let τ (n : ℕ) := if n = 0 then j else q
    refine test₀.send ht₀ ?_ τ st z
    intro σ a b
    rw [step_std] at a
    change Script.Child m (σ 0) (σ 1) at a
    change Script.digit m (σ 1) = 0 at b
    change Script.width m (σ 1) + 1 = Script.width m (σ 0)
    rw [Script.width,(Script.expr_step a).2,b,zero_width (Script.shape m (σ 0))
      (List.length_pos_iff.mpr (Script.expr_step a).1)]
    have t := List.length_pos_iff.mpr (Script.expr_step a).1
    unfold Seed.last Script.width
    omega
  right
  change B.test _ _ ((addNo ht₀).eval A _ _)
  rw [add_start]
  exact h
#print axioms twin_zero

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
