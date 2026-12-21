import OneYTruth.WeakTR.PortRightAscend

/-! A numerical ancestor factors through the first parent and conversely. -/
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

theorem ascend_up (m : ℕ) (ι r x y v : N)
    (h : B.test lessIndex y ((widthNo ht₀ m).app ι)) (p : Parent A m ι r y v)
    (t : v = x ∨ Ascends A m ι r x v) : Ascends A m ι r x y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let test₀ := ((V3.lt (V0.use (widthNo ht₀ m))).imp ((V0.parent V1 V3 V4 A m).imp (((V4.eq V2).or (ascendsTerm V0 V1 V2 V4 A m)).imp (ascendsTerm V0 V1 V2 V3 A m))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then r else if n = 2 then x else if n = 3 then y else v
  refine test₀.send ht₀ ?_ τ h p t
  intro σ h p t
  change (σ 3) < Script.width m (σ 0) at h
  change Script.atPar m (σ 0) (σ 1) (σ 3) = some (σ 4) at p
  change (σ 4) = (σ 2) ∨ Script.reaches m (σ 0) (σ 1) (σ 2) (σ 4) at t
  change Script.reaches m (σ 0) (σ 1) (σ 2) (σ 3)
  rw [Script.atPar_eq h] at p
  have l := (show Seed.anc (Script.expr m (σ 0)) (σ 1) (σ 4) (σ 3) from .direct p).lt
  rw [Script.reaches_iff h]
  rcases t with t|t
  · rw [← t];exact .direct p
  exact .step ((Script.reaches_iff (l.trans h)).mp t) p

theorem ascend_down (m : ℕ) (ι r x y : N)
    (h : B.test lessIndex y ((widthNo ht₀ m).app ι)) (t : Ascends A m ι r x y) :
    ∃ v, Parent A m ι r y v ∧ (v = x ∨ Ascends A m ι r x v) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let test₀ := ((V3.lt (V0.use (widthNo ht₀ m))).imp ((ascendsTerm V0 V1 V2 V3 A m).imp (((V0.parent V1 V3 V4 A m).and ((V4.eq V2).or (ascendsTerm V0 V1 V2 V4 A m))).ex 4)))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then r else if n = 2 then x else if n = 3 then y else A.raw.zero
  refine test₀.send ht₀ ?_ τ h t
  intro σ h t
  change (σ 3) < Script.width m (σ 0) at h
  change Script.reaches m (σ 0) (σ 1) (σ 2) (σ 3) at t
  change ∃ v, Script.atPar m (σ 0) (σ 1) (σ 3) = some v ∧ (v = (σ 2) ∨ Script.reaches m (σ 0) (σ 1) (σ 2) v)
  rw [Script.atPar_eq h]
  cases (Script.reaches_iff h).mp t with
  | direct p => exact ⟨_,p,.inl rfl⟩
  | @step z _ d p =>
    have l := (show Seed.anc (Script.expr m (σ 0)) (σ 1) z (σ 3) from .direct p).lt
    exact ⟨_,p,.inr ((Script.reaches_iff (l.trans h)).mpr d)⟩
#print axioms ascend_down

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
