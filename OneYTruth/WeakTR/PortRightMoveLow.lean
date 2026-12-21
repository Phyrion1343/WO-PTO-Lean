import OneYTruth.WeakTR.PortRightExtent
import OneYTruth.WeakTR.TailIssue
import OneYTruth.WeakTR.MinPath
import OneYTruth.WeakTR.MinDigits

/-! Section 7. The simple moves and the initial embedding are definable over the coded sets. -/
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
def FirstRange (A : Numbers B) (n : ℕ) (i x : Obj A) :=
  ∃ j : ℕ, j < n ∧ i = slot A j ∧ x = slot A (7+j)

omit [Nonempty N] [Nonempty R] in
theorem firstRange_low (A : Numbers B) (n : ℕ) : WRel (FirstRange A n) := by
  induction n with
  | zero =>
    intro X Γ p q u v
    refine (Defined.arithmetic s (u.eq u)).neg.congr ?_
    exact fun _ => ⟨fun h => (h rfl).elim,fun ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro X Γ p q u v
    refine ((ih u v).or ((Defined.arithmetic s (u.eq (.const _ (slot A n)))).and
      (Defined.arithmetic s (v.eq (.const _ (slot A (7+n))))))).congr ?_
    intro τ
    constructor
    · rintro (⟨j,t,l,r⟩|⟨l,r⟩)
      · exact ⟨j,by omega,l,r⟩
      exact ⟨n,by omega,l,r⟩
    rintro ⟨j,h,l,r⟩
    by_cases e : j = n
    · subst j
      exact .inr ⟨l,r⟩
    exact .inl ⟨j,by omega,l,r⟩

omit [Nonempty N] [Nonempty R] in
theorem atStart_low (A : Numbers B) (n : ℕ) : WRel (AtStart A n) :=
  firstRange_low s A (length (n+1))

#print axioms atStart_low

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
