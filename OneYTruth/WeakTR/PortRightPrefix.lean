import OneYTruth.WeakTR.PortRightFired

/-! Every leg and both statistics of a retained prefix column survive an actual step. -/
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
theorem prefix_stats (m : ℕ) (ι j u i : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (l : B.test lessIndex i u) (v : B.test lessIndex i ((widthNo ht₀ m).app j)) :
    (heightNo ht₀ m).eval A j i = (heightNo ht₀ m).eval A ι i ∧
    (topNo ht₀ m).eval A j i = (topNo ht₀ m).eval A ι i := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let out := ((V1.call V3 (heightNo ht₀ m) A).eq (V0.call V3 (heightNo ht₀ m) A)).and
    ((V1.call V3 (topNo ht₀ m) A).eq (V0.call V3 (topNo ht₀ m) A))
  let test₀ := (V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V2.succ A)).imp
    ((V3.lt V2).imp ((V3.lt (V1.use (widthNo ht₀ m))).imp out)))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then u else i
  refine test₀.send ht₀ ?_ τ st wd l v
  intro σ e n h t
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 2)+1 at n
  change (σ 3) < (σ 2) at h
  change (σ 3) < Script.width m (σ 1) at t
  have k : σ 3 < Script.width m (σ 0) := by omega
  have b : σ 3 < Seed.last (Script.expr m (σ 0)) := by unfold Seed.last; rw [← Script.width]; omega
  have a := Seed.frozen (Script.expr m (σ 0)) (Script.digit m (σ 1))
  change Script.atHeight m (σ 1) (σ 3) = Script.atHeight m (σ 0) (σ 3) ∧
    Script.atTop m (σ 1) (σ 3) = Script.atTop m (σ 0) (σ 3)
  rw [Script.atHeight_eq t,Script.atTop_eq t,Script.atHeight_eq k,Script.atTop_eq k,(Script.expr_step e).2]
  exact ⟨(a.height b).symm,(a.topValue b).symm⟩

theorem prefix_leg (m : ℕ) (ι j u i : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (l : B.test lessIndex i u) (v : B.test lessIndex i ((widthNo ht₀ m).app j)) (r y : N) :
    Parent A m ι r i y ↔ Parent A m j r i y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let p := V0.parent V4 V3 V5 A m
  let q := V1.parent V4 V3 V5 A m
  let out := (p.imp q).and (q.imp p)
  let test₀ := (V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V2.succ A)).imp
    ((V3.lt V2).imp ((V3.lt (V1.use (widthNo ht₀ m))).imp out)))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then u else if n = 3 then i else if n = 4 then r else y
  suffices w : (Parent A m ι r i y → Parent A m j r i y) ∧ (Parent A m j r i y → Parent A m ι r i y) from ⟨w.1,w.2⟩
  refine test₀.send ht₀ ?_ τ st wd l v
  intro σ e n h t
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 2)+1 at n
  change (σ 3) < (σ 2) at h
  change (σ 3) < Script.width m (σ 1) at t
  have k : σ 3 < Script.width m (σ 0) := by omega
  have b : σ 3 < Seed.last (Script.expr m (σ 0)) := by unfold Seed.last; rw [← Script.width]; omega
  have a := Seed.frozen (Script.expr m (σ 0)) (Script.digit m (σ 1))
  change (Script.atPar m (σ 0) (σ 4) (σ 3) = some (σ 5) → Script.atPar m (σ 1) (σ 4) (σ 3) = some (σ 5)) ∧
    (Script.atPar m (σ 1) (σ 4) (σ 3) = some (σ 5) → Script.atPar m (σ 0) (σ 4) (σ 3) = some (σ 5))
  rw [Script.atPar_eq k,Script.atPar_eq t,(Script.expr_step e).2]
  have eq : Seed.par (Script.expr m (σ 0)) (σ 4) (σ 3) =
      Seed.par (expand (Script.expr m (σ 0)) (Script.digit m (σ 1))) (σ 4) (σ 3) := (a.rows _).2 _ b
  rw [eq]
  exact ⟨id,id⟩
#print axioms prefix_leg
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
