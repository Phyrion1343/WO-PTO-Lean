import OneYTruth.WeakTR.PortRightOrder

/-! There is no gap between the actual copies, even for a nonstandard copy count. -/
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
variable (A : Numbers B)
set_option maxHeartbeats 3600000

theorem shift_onto (m : ℕ) (ι j k r x u y : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (pay : Script.Internal.Pays A m ι k r x) (l : B.test lessIndex y ((widthNo ht₀ m).app j)) :
    ∃ b i, Valid A x u ((countNo ht₀ m).app j) b i ∧ moveTo ht₀ A m ι b i = y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let V6 := variableAt B 6
  let V7 := variableAt B 7
  let V8 := variableAt B 8
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V5.succ A)).imp ((V0.pays V2 V3 V4 A m).imp ((V6.lt (V1.use (widthNo ht₀ m))).imp ((((((V1.use (countNo ht₀ m)).lt V7).not.and ((V8.lt V5).and ((V7.eq (nullAt A)).or (V8.lt V4).not))).and ((shiftTerm ht₀ V0 V7 V8 A m).eq V6)).ex 8).ex 7)))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then k else if n = 3 then r else if n = 4 then x else if n = 5 then u else if n = 6 then y else if n = 7 then A.raw.zero else A.raw.zero
  refine test₀.send ht₀ ?_ τ st wd pay l
  intro σ e n p h
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 5)+1 at n
  change Script.atRoot m (σ 0) = some ((σ 2),(σ 3),(σ 4)) at p
  change (σ 6) < Script.width m (σ 1) at h
  obtain ⟨a,t⟩ := child_shape e n p
  rw [t] at h
  obtain ⟨b,i,v,w⟩ := label_onto a h
  refine ⟨b,i,⟨not_lt.mpr v.1,v.2.1,v.2.2.imp_right not_lt.mpr⟩,?_⟩
  exact (relocate_label n p).trans w

theorem shift_fixed (m : ℕ) (ι k r x b i : N)
    (pay : Script.Internal.Pays A m ι k r x) (l : B.test lessIndex i x) :
    moveTo ht₀ A m ι b i = i := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let test₀ := ((V0.pays V1 V2 V3 A m).imp ((V5.lt V3).imp ((shiftTerm ht₀ V0 V4 V5 A m).eq V5)))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then k else if n = 2 then r else if n = 3 then x else if n = 4 then b else i
  refine test₀.send ht₀ ?_ τ pay l
  intro σ p v
  change Script.atRoot m (σ 0) = some ((σ 1),(σ 2),(σ 3)) at p
  change (σ 5) < (σ 3) at v
  change relocate m (σ 0) (σ 4) (σ 5) = (σ 5)
  simp [relocate,Script.rootCol,p,v]

#print axioms shift_onto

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
