import OneYTruth.WeakTR.PortLiteralUpperBlock

/-! Reading the whole upper-block condition in a history. -/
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


noncomputable def highTest (m i _j : ℕ) :=
  whole m i 0 3 (Script.width m i) ∧ atHeight m i 0 = 0 ∧ atTop m i 0 = 1 ∧
    atHeight m i 1 = 1 ∧ atTop m i 1 = 2 ∧ atPar m i 0 1 = some 0 ∧
    atHeight m i 2 = 1 ∧ atTop m i 2 = 1 ∧ atPar m i 0 2 = some 1

theorem high_iff : highTest m i 0 ↔ UpperBlock (expr m i) := by
  have w : 3 ≤ Script.width m i → (highTest m i 0 ↔ UpperBlock (expr m i)) := by
    intro l
    unfold highTest
    rw [whole_iff,atHeight_eq (by omega : 0 < Script.width m i),atTop_eq (by omega : 0 < Script.width m i),
      atHeight_eq (by omega : 1 < Script.width m i),atTop_eq (by omega : 1 < Script.width m i),
      atPar_eq (by omega : 1 < Script.width m i),atHeight_eq (by omega : 2 < Script.width m i),
      atTop_eq (by omega : 2 < Script.width m i),atPar_eq (by omega : 2 < Script.width m i)]
    constructor
    · rintro ⟨b,d,t,u,e,f,a,g,j⟩
      exact ⟨b,⟨d,t,Seed.Chip.of_top u e f (by intros;omega)⟩,⟨a,g⟩,j⟩
    intro r
    exact ⟨r.basin,r.base.zero,r.base.head,r.base.ht,r.base.tip,r.base.chip.bottom,
      r.four.height,r.four.tip,r.leg⟩
  exact ⟨fun h => (w h.1.2.1).mp h,fun h => (w h.basin.2.1).mpr h⟩

theorem high_pr (m : ℕ) : PrimrecRel (highTest m) := by
  have i := @Primrec.fst ℕ ℕ _ _
  have g (x y : ℕ) := Primrec.eq.comp ((atHeight_pr m).comp i (Primrec.const x)) (Primrec.const y)
  have t (x y : ℕ) := Primrec.eq.comp ((atTop_pr m).comp i (Primrec.const x)) (Primrec.const y)
  have r (x y : ℕ) := Primrec.eq.comp (atPar_pr m i (Primrec.const 0) (Primrec.const x))
    (Primrec.const (some y))
  exact (whole_pr m i (Primrec.const 0) (Primrec.const 3) ((width_pr m).comp i)).and
    ((g 0 0).and ((t 0 1).and ((g 1 1).and ((t 1 2).and ((r 1 0).and
      ((g 2 1).and ((t 2 1).and (r 2 1))))))))

noncomputable def highIndex (m : ℕ) :=
  (standard_names (highTest m) (PrimrecPred.computablePred (high_pr m)).to_re).choose

theorem high_std (m : ℕ) : ACA.standard (highIndex m) = highTest m :=
  (standard_names _ (PrimrecPred.computablePred (high_pr m)).to_re).choose_spec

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
