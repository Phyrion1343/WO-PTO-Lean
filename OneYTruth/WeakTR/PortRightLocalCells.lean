import OneYTruth.WeakTR.PortRightBranchCells

/-! Panel equality at zero offset preserves row data and every leg with an internal target. -/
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
theorem panel_stats (m : ℕ) (i j x : N)
    (p : FitsPanel A m i j (digit A 3) A.raw.zero)
    (l : ¬ B.test lessIndex x (digit A 3))
    (h : B.test lessIndex x ((widthNo ht₀ m).app i)) :
    (heightNo ht₀ m).eval A i x = (heightNo ht₀ m).eval A j x ∧
    (topNo ht₀ m).eval A i x = (topNo ht₀ m).eval A j x := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((panelTerm V0 V1 (constAt A 3) (nullAt A) A m).imp ((V2.lt (constAt A 3)).not.imp ((V2.lt (V0.use (widthNo ht₀ m))).imp (((V0.call V2 (heightNo ht₀ m) A).eq (V1.call V2 (heightNo ht₀ m) A)).and ((V0.call V2 (topNo ht₀ m) A).eq (V1.call V2 (topNo ht₀ m) A))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else x
  refine test₀.send ht₀ ?_ τ p l h
  intro σ q a b
  change ¬ (σ 2) < 3 at a
  obtain ⟨k,v,_⟩ := (q.2.2 _ b).resolve_left a
  exact ⟨k.symm,v.symm⟩

theorem panel_leg (m : ℕ) (i j x y r : N)
    (p : FitsPanel A m i j (digit A 3) A.raw.zero)
    (l : ¬ B.test lessIndex x (digit A 3)) (k : ¬ B.test lessIndex y (digit A 3))
    (h : B.test lessIndex x ((widthNo ht₀ m).app i))
    (w : B.test lessIndex r ((heightNo ht₀ m).eval A j x))
    (q : Parent A m j r x y) : Parent A m i r x y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let test₀ := ((panelTerm V0 V1 (constAt A 3) (nullAt A) A m).imp ((V2.lt (constAt A 3)).not.imp ((V3.lt (constAt A 3)).not.imp ((V2.lt (V0.use (widthNo ht₀ m))).imp ((V4.lt (V1.call V2 (heightNo ht₀ m) A)).imp ((V1.parent V4 V2 V3 A m).imp (V0.parent V4 V2 V3 A m)))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then x else if n = 3 then y else r
  refine test₀.send ht₀ ?_ τ p l k h w q
  intro σ e a b c d g
  change ¬ (σ 2) < 3 at a
  change ¬ (σ 3) < 3 at b
  change Script.atHeight m (σ 1) (σ 2) > (σ 4) at d
  obtain ⟨u,_,v⟩ := (e.2.2 _ c).resolve_left a
  have t := v (σ 4) (by change Script.atHeight m (σ 1) (σ 2) = _ at u; rw [← u]; exact d)
  change Script.atPar m (σ 1) (σ 4) (σ 2) = some (σ 3) at g
  change Script.atPar m (σ 0) (σ 4) (σ 2) = some (σ 3)
  change Seed.localRef 3 (Script.atPar m (σ 1) (σ 4) (σ 2)) = Seed.localRef 3 (Script.atPar m (σ 0) (σ 4) (σ 2)) at t
  rw [g,Seed.localRef,if_neg b] at t
  cases e' : Script.atPar m (σ 0) (σ 4) (σ 2) with
  | none => rw [e'] at t; contradiction
  | some z =>
    rw [e',Seed.localRef] at t
    split at t
    · contradiction
    have h := Option.some.inj t
    exact congrArg some (by omega)
#print axioms panel_leg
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
