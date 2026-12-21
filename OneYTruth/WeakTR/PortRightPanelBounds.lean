import OneYTruth.WeakTR.PortRightEmptyMark

/-! The interval and the shorter work history have the same length, including the singleton case. -/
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

theorem panel_bounds (m : ℕ) (i b : N) :
    let a := Script.Internal.plus ht₀ A (digit A 3) b
    let e := Script.Internal.plus ht₀ A ((widthNo ht₀ m).app i) b
    (B.test lessIndex a e → B.test lessIndex (digit A 3) ((widthNo ht₀ m).app i)) ∧
    (B.test lessIndex (A.raw.S a) e → B.test lessIndex (digit A 4) ((widthNo ht₀ m).app i)) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let test₀ := (((((constAt A 3).call V1 (addNo ht₀) A).lt ((V0.use (widthNo ht₀ m)).call V1 (addNo ht₀) A)).imp ((constAt A 3).lt (V0.use (widthNo ht₀ m)))).and (((((constAt A 3).call V1 (addNo ht₀) A).succ A).lt ((V0.use (widthNo ht₀ m)).call V1 (addNo ht₀) A)).imp ((constAt A 4).lt (V0.use (widthNo ht₀ m)))))
  let τ (n : ℕ) := if n = 0 then i else b
  refine test₀.send ht₀ ?_ τ
  intro σ
  change (3+(σ 1) < Script.width m (σ 0) + (σ 1) → 3 < Script.width m (σ 0)) ∧
    (3+(σ 1)+1 < Script.width m (σ 0) + (σ 1) → 4 < Script.width m (σ 0))
  omega

include ht₀ in
theorem basin_bounds (m : ℕ) (j x a b : N) (p : HasBasin A m j x a b) :
    B.test lessIndex x a ∧ ¬B.test lessIndex b a ∧ ¬B.test lessIndex ((widthNo ht₀ m).app j) b := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((basinTerm V0 V1 V2 V3 A m).imp ((V1.lt V2).and ((V3.lt V2).not.and ((V0.use (widthNo ht₀ m)).lt V3).not)))
  let τ (n : ℕ) := if n = 0 then j else if n = 1 then x else if n = 2 then a else b
  refine test₀.send ht₀ ?_ τ p
  intro σ w
  exact ⟨w.1,w.2.1.not_gt,w.2.2.1.not_gt⟩

theorem inner_size (m : ℕ) (j x a : N)
    (p : HasBasin A m j x a ((widthNo ht₀ m).app j))
    (g : B.test (withinIndex m) j a) :
    B.test lessIndex (A.raw.S a) ((widthNo ht₀ m).app j) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((basinTerm V0 V1 V2 (V0.use (widthNo ht₀ m)) A m).imp ((V0.rel V2 (withinIndex m)).imp ((V2.succ A).lt (V0.use (widthNo ht₀ m)))))
  let τ (n : ℕ) := if n = 0 then j else if n = 1 then x else a
  refine test₀.send ht₀ ?_ τ p g
  intro σ _ g
  rw [within_std] at g
  change withinCut m (σ 0) (σ 2) at g
  change (σ 2)+1 < Script.width m (σ 0)
  rw [withinCut_iff] at g
  rcases g with ⟨_,_,v,t⟩|⟨_,v,t⟩ <;>
    have d := v.trans_lt (Seed.left_of_hit t) <;> unfold Seed.last at d <;> unfold Script.width <;> omega

#print axioms inner_size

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
