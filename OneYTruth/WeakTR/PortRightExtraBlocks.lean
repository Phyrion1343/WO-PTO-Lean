import OneYTruth.WeakTR.PortRightEqualBlocks

/-! On a b at row zero payment the extra copies are themselves an independent gate suffix. The first copy is exactly the zero child. -/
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
open Seed in
theorem extra_blocks (m : ℕ) (i j p u : N)
    (st : B.test (stepIndex m) i j) (z : B.test (stepIndex m) i p)
    (cnt : (countNo ht₀ m).app p = A.raw.zero)
    (d : (widthNo ht₀ m).app i = A.raw.S u)
    (pay : Script.Internal.Pays A m i A.raw.zero A.raw.zero (digit A 3))
    (h : (heightNo ht₀ m).eval A i (digit A 3) = digit A 1)
    (v : (topNo ht₀ m).eval A i (digit A 3) = digit A 1)
    (q : Parent A m i A.raw.zero (digit A 3) A.raw.zero)
    (pos : B.test lessIndex A.raw.zero ((countNo ht₀ m).app j)) :
    HasBasin A m j A.raw.zero u ((widthNo ht₀ m).app j) ∧
    B.test lessIndex u ((widthNo ht₀ m).app j) ∧
    (widthNo ht₀ m).app p = u ∧ FitsPanel A m p j (digit A 3) A.raw.zero := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((V0.rel V1 (stepIndex m)).imp ((V0.rel V2 (stepIndex m)).imp (((V2.use (countNo ht₀ m)).eq (nullAt A)).imp (((V0.use (widthNo ht₀ m)).eq (V3.succ A)).imp ((V0.pays (nullAt A) (nullAt A) (constAt A 3) A m).imp (((V0.call (constAt A 3) (heightNo ht₀ m) A).eq (constAt A 1)).imp (((V0.call (constAt A 3) (topNo ht₀ m) A).eq (constAt A 1)).imp ((V0.parent (nullAt A) (constAt A 3) (nullAt A) A m).imp (((nullAt A).lt (V1.use (countNo ht₀ m))).imp ((basinTerm V1 (nullAt A) V3 (V1.use (widthNo ht₀ m)) A m).and ((V3.lt (V1.use (widthNo ht₀ m))).and (((V2.use (widthNo ht₀ m)).eq V3).and (panelTerm V2 V1 (constAt A 3) (nullAt A) A m)))))))))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then p else u
  refine test₀.send ht₀ ?_ τ st z cnt d pay h v q pos
  intro σ e e' c n g h t q l
  rw [step_std] at e e'
  change Script.Child m (σ 0) (σ 1) at e
  change Script.Child m (σ 0) (σ 2) at e'
  change Script.digit m (σ 2) = 0 at c
  change Script.width m (σ 0) = (σ 3) + 1 at n
  change Script.atRoot m (σ 0) = some (0,0,3) at g
  obtain ⟨cut,f⟩ := child_shape e n g
  have y : 3 < Script.width m (σ 0) := by omega
  have a : (σ 3) = last (Script.expr m (σ 0)) := by unfold last;rw [← Script.width,n];omega
  have hit := (Script.atRoot_iff (by omega : 0 < Script.width m (σ 0))).mp g
  change Script.atHeight m (σ 0) 3 = 1 at h
  change Script.atTop m (σ 0) 3 = 1 at t
  change Script.atPar m (σ 0) 0 3 = some 0 at q
  change 0 < Script.digit m (σ 1) at l
  rw [Script.atHeight_eq y] at h
  rw [Script.atTop_eq y] at t
  rw [Script.atPar_eq y] at q
  have w : (σ 3) < Script.width m (σ 1) := by
    rw [f]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos l (Nat.sub_pos_of_lt cut))
  have f' := (child_shape e' n g).2
  rw [c,zero_mul,add_zero] at f'
  change whole m (σ 1) 0 (σ 3) (Script.width m (σ 1)) ∧ (σ 3) < Script.width m (σ 1) ∧
    Script.width m (σ 2) = (σ 3) ∧ panelCheck m (σ 2) (σ 1) 3 0
  refine ⟨?_,w,f',panelCheck_iff.mpr ⟨by change 3 ≤ Script.width m (σ 2);omega,
    by change Script.width m (σ 2) + 0 ≤ Script.width m (σ 1);omega,?_⟩⟩
  · rw [whole_iff,a,Script.width,(Script.expr_step e).2]
    exact copied_blocks hit ⟨h,t⟩ q _
  intro x _ l'
  change x < Script.width m (σ 2) at l'
  have r : x < last (Script.expr m (σ 0)) := by omega
  rw [Nat.add_zero,Nat.add_zero,(Script.expr_step e).2,(Script.expr_step e').2,
    ← signature_fixed (frozen _ _) r,← signature_fixed (frozen _ _) r]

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
