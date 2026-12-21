import OneYTruth.WeakTR.PortRightSeed

/-! Read the genuine history at index zero in an arbitrary arithmetic of the source theory. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem initial_expr (m : ℕ) : Script.expr m 0 = Seed.F m :=
  ZeroY.Expr.ext ((Script.reads _ _).trans rfl)

section
omit s [Nonempty R] [Nonempty O]
variable (A : Numbers B)

omit [Nonempty N] in
theorem digit_eq (n : ℕ) : atNum A n = digit A n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg A.raw.S ih

theorem first_width (m : ℕ) :
    num A ((widthNo ht₀ m).app A.raw.zero) = slot A (7 + length (m+1)) := by
  rw [Script.Internal.size ht₀ A m A.raw.zero,digit_eq]
  rw [show 7 + length (m+1) = 11+m*3 by unfold length; omega]
  rfl

theorem initial_values {m i : ℕ} (n : i < (Seed.F m).values.length) :
    (heightNo ht₀ m).eval A A.raw.zero (digit A i) = digit A (Seed.ht (Seed.F m) i) ∧
    (topNo ht₀ m).eval A A.raw.zero (digit A i) = digit A (Seed.top (Seed.F m) i) := by
  have v : i < Script.width m 0 := by rw [Script.width,initial_expr]; exact n
  let k := constAt A i
  let D := (((nullAt A).call k (heightNo ht₀ m) A).eq (constAt A (Seed.ht (Seed.F m) i))).and
    (((nullAt A).call k (topNo ht₀ m) A).eq (constAt A (Seed.top (Seed.F m) i)))
  simp only [← digit_eq]
  refine D.send ht₀ ?_ (fun _ => A.raw.zero)
  intro σ
  rw [Script.atHeight_eq v,Script.atTop_eq v,initial_expr]
  exact ⟨rfl,rfl⟩

include ht₀ in
theorem initial_edge {m i r j : ℕ} (n : i < (Seed.F m).values.length)
    (p : Seed.par (Seed.F m) r i = some j) :
    Parent A m A.raw.zero (digit A r) (digit A i) (digit A j) := by
  have v : i < Script.width m 0 := by rw [Script.width,initial_expr]; exact n
  let D := (nullAt A).parent (constAt A r) (constAt A i) (constAt A j) A m
  simp only [← digit_eq]
  refine D.send ht₀ ?_ (fun _ => A.raw.zero)
  intro σ
  rwa [Script.atPar_eq v,initial_expr]
end

#print axioms initial_values
#print axioms initial_edge

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
