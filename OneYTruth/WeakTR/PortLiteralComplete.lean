import OneYTruth.WeakTR.PortLiteralPrefix

/-! Removal of the work-segment restriction and completion of the lower bound. The induction parameter m is external. -/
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

open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem history_good (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (A : Numbers B) :
    ¬Bad (HistoryMove A M) (num A A.raw.zero) := by
  intro bad
  obtain ⟨_,_,book⟩ := work_ranks s ht₀ A M
  obtain ⟨p,e,g,f⟩ := empty_virtual ht₀ A M
  refine no_upper s book ⟨p,_,?_,bad,g,f⟩
  intro b
  obtain ⟨j,d⟩ := minimal_child s ht₀ b
  have t := step_positive ht₀ A M _ _ ((history_eq _ _ _ _).mp d.1.1)
  rw [e] at t
  exact A.zero _ t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem all_stops (m : ℕ) : Script.Stops m := by
  intro N R O _ _ _ B s h A f path
  obtain ⟨i,bad⟩ := start_bad s h path
  rw [Script.Internal.first h A] at bad
  exact history_good s h m A bad

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem lower_bound : PairPTO.rho point ≤ Source.pto true := Script.bound all_stops

#print axioms history_good
#print axioms all_stops
#print axioms lower_bound


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
