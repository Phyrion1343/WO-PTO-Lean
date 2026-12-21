import OneYTruth.WeakTR.PortRightExposed

/-! The last positive leg and top determine the actual root returned by the search. -/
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

theorem final_root (A : Numbers B) (m : ℕ) (ι x r y : N)
    (wd : (widthNo ht₀ m).app ι = A.raw.S x)
    (ht : (heightNo ht₀ m).eval A ι x = A.raw.S r)
    (par : Parent A m ι r x y) :
    ((topNo ht₀ m).eval A ι x = atNum A 1 ∧ Script.Internal.Pays A m ι A.raw.zero r y) ∨
    ((topNo ht₀ m).eval A ι x = atNum A 2 ∧ Script.Internal.Pays A m ι (atNum A 1) A.raw.zero y) := by
  let i := variableAt B 0
  let u := variableAt B 1
  let j := variableAt B 2
  let q := variableAt B 3
  let one := constAt A 1
  let v := i.call u (topNo ht₀ m) A
  let l := ((v.eq one).and (i.pays (nullAt A) j q A m)).or
    ((v.eq (constAt A 2)).and (i.pays one (nullAt A) q A m))
  let t := ((i.use (widthNo ht₀ m)).eq (u.succ A)).imp
    (((i.call u (heightNo ht₀ m) A).eq (j.succ A)).imp ((i.parent j u q A m).imp l))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then x else if n = 2 then r else y
  refine t.send ht₀ ?_ τ wd ht par
  intro σ n a e
  change Script.width m (σ 0) = σ 1 + 1 at n
  have size : σ 1 < Script.width m (σ 0) := by omega
  have pos : 0 < Script.width m (σ 0) := by omega
  have eq : σ 1 = Seed.last (Script.expr m (σ 0)) := by unfold Seed.last; rw [← Script.width,n]; omega
  change Script.atPar m (σ 0) (σ 2) (σ 1) = some (σ 3) at e
  change Script.atHeight m (σ 0) (σ 1) = σ 2 + 1 at a
  change Script.atTop m (σ 0) (σ 1) = 1 ∧ Script.atRoot m (σ 0) = some (0,σ 2,σ 3) ∨
    Script.atTop m (σ 0) (σ 1) = 2 ∧ Script.atRoot m (σ 0) = some (1,0,σ 3)
  rw [Script.atPar_eq size,eq] at e
  rw [Script.atHeight_eq size,eq] at a
  rw [Script.atTop_eq size,eq,Script.atRoot_iff pos,Script.atRoot_iff pos]
  exact Seed.read_tip (Script.shape _ _) (eq ▸ size) a e
end
#print axioms final_root

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
