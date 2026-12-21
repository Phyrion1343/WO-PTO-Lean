import OneYTruth.WeakTR.PortRightDeltaGate

/-! The bottom chain to b certifies the entire new basin without any extra prefix hypothesis. -/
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
theorem issue_interval (m : ℕ) (i j p u : N)
    (st : B.test (stepIndex m) i j)
    (d : (widthNo ht₀ m).app i = A.raw.S u)
    (pay : Script.Internal.Pays A m i A.raw.zero (digit A 1) (digit A 3))
    (h : (heightNo ht₀ m).eval A i (digit A 3) = digit A 1)
    (v : (topNo ht₀ m).eval A i (digit A 3) = digit A 1)
    (q : Parent A m i A.raw.zero u p)
    (pos : B.test lessIndex A.raw.zero ((countNo ht₀ m).app j)) :
    HasBasin A m j p u ((widthNo ht₀ m).app j) ∧ B.test lessIndex u ((widthNo ht₀ m).app j) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V3.succ A)).imp ((V0.pays (nullAt A) (constAt A 1) (constAt A 3) A m).imp (((V0.call (constAt A 3) (heightNo ht₀ m) A).eq (constAt A 1)).imp (((V0.call (constAt A 3) (topNo ht₀ m) A).eq (constAt A 1)).imp ((V0.parent (nullAt A) V3 V2 A m).imp (((nullAt A).lt (V1.use (countNo ht₀ m))).imp ((basinTerm V1 V2 V3 (V1.use (widthNo ht₀ m)) A m).and (V3.lt (V1.use (widthNo ht₀ m)))))))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then j else if n = 2 then p else u
  refine test₀.send ht₀ ?_ τ st d pay h v q pos
  intro σ e n g h t q l
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 3) + 1 at n
  change Script.atRoot m (σ 0) = some (0,1,3) at g
  obtain ⟨cut,f⟩ := child_shape e n g
  have y : 3 < Script.width m (σ 0) := by omega
  have u : (σ 3) < Script.width m (σ 0) := by omega
  have a : (σ 3) = last (Script.expr m (σ 0)) := by unfold last;rw [← Script.width,n];omega
  have hit := (Script.atRoot_iff (by omega : 0 < Script.width m (σ 0))).mp g
  change Script.atHeight m (σ 0) 3 = 1 at h
  change Script.atTop m (σ 0) 3 = 1 at t
  change Script.atPar m (σ 0) 0 (σ 3) = some (σ 2) at q
  change 0 < Script.digit m (σ 1) at l
  rw [Script.atHeight_eq y] at h
  rw [Script.atTop_eq y] at t
  rw [Script.atPar_eq u,a] at q
  have r : anc (Script.expr m (σ 0)) 0 3 (last (Script.expr m (σ 0))) :=
    down (show anc _ 1 3 _ from .direct hit.1) (Nat.zero_le _)
  have over : Over (Script.expr m (σ 0)) 3 := by
    intro z k b
    have m' : z ≤ last (Script.expr m (σ 0)) := by unfold last;omega
    have c : anc (Script.expr m (σ 0)) 0 3 z := m'.eq_or_lt.elim
      (fun w => w.symm ▸ r) (fun w => Seed.between r k w)
    obtain ⟨x,o⟩ := (level (word (Script.expr m (σ 0))) 0).parent_exists 0 _ (floor_le c).2
    exact ⟨x,not_lt.mp (fun v => no_through o v c),o⟩
  change whole m (σ 1) (σ 2) (σ 3) (Script.width m (σ 1)) ∧ (σ 3) < Script.width m (σ 1)
  constructor
  · rw [whole_iff,a,Script.width,(Script.expr_step e).2]
    exact issued_basin hit ⟨h,t⟩ over q _
  rw [f]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos l (Nat.sub_pos_of_lt cut))

#print axioms issue_interval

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
