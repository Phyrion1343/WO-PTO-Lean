import OneYTruth.WeakTR.PortRightMotion
import OneYTruth.WeakTR.TermGraph

/-! The numerical copy of a position is a definable relation in every model. -/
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
theorem copy_def (m : ℕ) (ι : N) (p₀ : Shown B Γ p) (q₀ : Shown B Γ q) (l₀ : Shown B Γ l) :
    Defined B Γ (fun z => CopyTo ht₀ m ι (p z) (q z) (l z)) := by
  refine Defined.exN ?_
  intro Y Δ π h a x
  refine Defined.exN ?_
  intro Z Θ ρ k b y
  let t := (h.trans k).ground B
  refine (Defined.arithmetic s ((Expr.num A (k.num x)).eq (p₀.comp t))).and
    ((Defined.arithmetic s ((Expr.num A y).eq (q₀.comp t))).and ?_)
  have r : Known B Θ (fun z => moveTo ht₀ A m ι (a (ρ z)) (b z)) :=
    Known.apply (Known.pair A (Known.pair A (plain s (Term.const _)) (plain s (k.num x)))
      (plain s y)) (moveNo ht₀ m).value
  refine r.use (P:=fun z j => num A j = l (π (ρ z))) ?_
  intro X1 C1 π1 v1 m1 h1
  exact Defined.arithmetic s ((Expr.num A h1).eq ((l₀.comp t).comp (m1.ground B)))

#print axioms copy_def

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
