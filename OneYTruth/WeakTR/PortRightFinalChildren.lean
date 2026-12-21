import OneYTruth.WeakTR.PortRightStay

/-! A direct gate is the last kind of child of its host. A later visible child with larger first difference is impossible. -/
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

theorem GateAt.unit (g : GateAt S a) (p : par S 0 a = some x) :
    (word S).row.value a = (word S).row.value x + 1 := by
  have t := g.tip
  change (Numeric.rows (word S).row (ht S a)).value a = 1 at t
  rw [g.height] at t
  change (word S).row.difference a = 1 at t
  change (word S).row.forest.parent a = some x at p
  simp only [Row.difference,p] at t
  omega

theorem GateAt.no_later (g : GateAt S a) (p : par S 0 a = some x)
    (d : par S 0 y = some x) (q : a < y) :
    ht S y = 1 ∧ Seed.top S y = 1 := by
  let R := (word S).row
  have u : R.value a = R.value x + 1 := g.unit p
  have v : R.value x < R.value y := (R.parent_values d).2
  have w : R.value y ≤ R.value a := by
    by_contra! c
    have e := ((restrictedParent_some_iff linearForest R.value y x).mp d).2.2.2 a
      (ZeroY.linearParent_ancestor_of_lt q) ((word S).positive _) c
    exact e.not_gt (show anc S 0 x a from .direct p).lt
  have h : (Numeric.rows R 1).value y = 1 := by
    change R.difference y = 1
    change R.forest.parent y = some x at d
    simp only [Row.difference,d]
    omega
  have z : ht S y = 1 := by
    have l := (floor_le (show anc S 0 x y from .direct d)).2
    by_contra! t
    obtain ⟨p,b⟩ := (level (word S) 0).parent_exists 1 y (show 1 < ht S y by omega)
    have r := (Numeric.rows R 1).parent_values
      (show (Numeric.rows R 1).forest.parent y = some p from b)
    omega
  refine ⟨z,?_⟩
  change (Numeric.rows R (ht S y)).value y = 1
  rw [z]
  exact h

theorem Basin.later (v : Basin S x a b) (l : a < b) (r : a ≤ y)
    (d : par S 0 y = some x) : ht S y = 1 := by
  rcases v.2.2.2 a le_rfl l with ⟨g,e⟩|⟨z,q,e⟩
  · rcases r.eq_or_lt with rfl|r
    · exact g.height
    exact (g.no_later e d r).1
  exact (q.not_gt (show anc S 0 z a from .direct e).lt).elim

#print axioms Basin.later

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
