import OneYTruth.WeakTR.PortRightPrefix

/-! A prefix of the visible forest can be retained while the old terminal is erased or hidden. -/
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

structure Frozen (M : ℕ) (ι ι' : N) (u : Obj A) : Prop where
  step : B.test (stepIndex M) ι ι'
  fin : Register.Later u (width ht₀ A M ι)
  bound : Le u (width ht₀ A M ι')

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (fr₀ : Frozen ht₀ M ι₀ ι₁ u)
include fr₀
section
omit s [Nonempty R] [Nonempty O]
theorem Frozen.kept (m : mem i u) : mem i (width ht₀ A M ι₁) :=
  fr₀.bound.down (numeral_ord A _) m

theorem Frozen.stats (m : mem i u) (v : Stats ht₀ A M ι₀ i a b) :
    Stats ht₀ A M ι₁ i a b := by
  obtain ⟨_,rfl,rfl,rfl⟩ := v
  have l := fr₀.kept m
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ fr₀.fin.1)
  obtain ⟨p,q⟩ := prefix_stats ht₀ A _ _ _ _ _ fr₀.step (succ_eq fr₀.fin)
    ((SetTree.lt_num _ _ _).mp m) ((SetTree.lt_num _ _ _).mp l)
  exact ⟨_,rfl,congrArg _ p,congrArg _ q⟩

theorem Frozen.leg (m : mem i u) : Leg M ι₀ r i y ↔ Leg M ι₁ r i y := by
  have l := fr₀.kept m
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ fr₀.fin.1)
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,p⟩
    exact ⟨_,_,_,rfl,rfl,rfl,(prefix_leg ht₀ A _ _ _ _ _ fr₀.step (succ_eq fr₀.fin)
      ((SetTree.lt_num _ _ _).mp m) ((SetTree.lt_num _ _ _).mp l) _ _).mp p⟩
  rintro ⟨_,_,_,rfl,rfl,rfl,p⟩
  exact ⟨_,_,_,rfl,rfl,rfl,(prefix_leg ht₀ A _ _ _ _ _ fr₀.step (succ_eq fr₀.fin)
    ((SetTree.lt_num _ _ _).mp m) ((SetTree.lt_num _ _ _).mp l) _ _).mpr p⟩
end
#print axioms Frozen.leg

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
