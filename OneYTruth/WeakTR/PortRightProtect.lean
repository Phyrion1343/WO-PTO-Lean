import OneYTruth.WeakTR.PortRightPanelCode

/-! A height-one direct gate has value one in its first row. No positive-row ancestor can jump over it. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}

structure GateAt (S : ZeroY.Expr) (x : ℕ) : Prop where
  height : ht S x = 1
  tip : Seed.top S x = 1

theorem GateAt.first (g : GateAt S x) (l : anc S 0 x y) (q : par S 1 y = some z) :
    x ≤ z := by
  let R := (word S).row
  have v : R.difference x = 1 := by
    have t := g.tip
    change (Numeric.rows R (ht S x)).value x = 1 at t
    rw [g.height] at t
    exact t
  obtain ⟨_,a,b,c⟩ := (restrictedParent_some_iff R.forest R.difference y z).mp q
  exact c x (ParentForest.ancestor_to_zeroY l) (by omega) (by omega)

theorem GateAt.barrier (g : GateAt S x) (l : anc S 0 x y)
    (q : anc S 1 z y) : x ≤ z := by
  induction q with
  | direct p => exact g.first l p
  | @step w y r p ih =>
    have h := g.first l p
    rcases h.eq_or_lt with h|h
    · have b := (floor_le r).2
      rw [← h,g.height] at b
      omega
    exact ih (Seed.between l h (show anc S 1 w y from .direct p).lt)

theorem GateAt.positive (g : GateAt S x) (l : x = y ∨ anc S 0 x y)
    (u : 0 < r) (q : anc S r z y) : x ≤ z := by
  rcases l with rfl|l
  · have t := (floor_le q).2
    rw [g.height] at t
    omega
  exact g.barrier l (down q u)

#print axioms GateAt.positive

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
