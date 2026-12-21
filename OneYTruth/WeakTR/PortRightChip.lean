import OneYTruth.WeakTR.PortRightProfile

/-! Transfer the exact top and every row of a chip. The bound on r is internal. -/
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
variable {iₐ jₐ hₐ vₐ yₐ : ℕ}
variable (A : Numbers B)
    (ch₀ : Seed.Chip (Seed.F M) iₐ hₐ vₐ jₐ yₐ) (lim₀ : iₐ < (Seed.F M).values.length)
include ch₀ lim₀

theorem chip_stats :
    Stats ht₀ A M A.raw.zero (slot A iₐ) (slot A hₐ) (slot A vₐ) := by
  have hh : Seed.ht (Seed.F M) iₐ = hₐ := ch₀.ht
  have vv : Seed.top (Seed.F M) iₐ = vₐ := by
    change (band (Seed.F M) 0 (Seed.ht (Seed.F M) iₐ)).value iₐ = _
    rw [hh]
    exact ch₀.tip
  rw [← hh,← vv]
  exact init_stats ht₀ A lim₀

include ht₀ in
theorem chip_base : Leg M A.raw.zero (zero A) (slot A iₐ) (slot A jₐ) :=
  init_leg ht₀ A (r:=0) lim₀ ch₀.bottom

include ht₀ in
theorem chip_leg {r : Obj A} (pos : mem (zero A) r) (high : mem r (slot A hₐ)) :
    Leg M A.raw.zero r (slot A iₐ) (slot A yₐ) := by
  obtain ⟨j,l,rfl⟩ := (below_slot A hₐ _).mp high
  exact init_leg ht₀ A lim₀ (ch₀.inner j ((slot_lt A 0 j).mp pos) l)
end

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem slot_next (A : Numbers B) (n : ℕ) : Register.Later (slot A n) (slot A (n+1)) :=
  ⟨(slot_lt _ _ _).mpr (Nat.lt_succ_self _),fun i t => (SetTree.successor A _ i).mp t⟩

#print axioms chip_stats
#print axioms chip_leg

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
