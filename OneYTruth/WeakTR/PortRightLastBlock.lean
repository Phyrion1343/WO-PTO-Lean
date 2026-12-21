import OneYTruth.WeakTR.PortRightLowReceipt

/-! In the working tree a payment to the initial 1 can only erase. The reserved prefix remains a complete independent work history. -/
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
include ht₀ in
theorem no_work_at_zero (m : ℕ) (i : N) (p : Script.Internal.Pays A m i A.raw.zero A.raw.zero A.raw.zero)
    (q : B.test (withinIndex m) i (digit A 3)) : False := by
  suffices A.raw.zero ≠ A.raw.zero from this rfl

  let V0 := variableAt B 0
  let test₀ := ((V0.pays (nullAt A) (nullAt A) (nullAt A) A m).imp ((V0.rel (constAt A 3) (withinIndex m)).imp ((nullAt A).eq (nullAt A)).not))
  let τ (n : ℕ) := i
  refine test₀.send ht₀ ?_ τ p q
  intro σ p q
  rw [within_std] at q
  change Script.atRoot m (σ 0) = some (0,0,0) at p
  change withinCut m (σ 0) 3 at q
  have f : 3 ≤ Script.rootCol m (σ 0) := q.2.2
  simp [Script.rootCol,p] at f

theorem frozen_panel (m : ℕ) (p i j : N)
    (v : FitsPanel A m p i (digit A 3) A.raw.zero)
    (l : B.test lessIndex ((widthNo ht₀ m).app p) ((widthNo ht₀ m).app i))
    (st : B.test (stepIndex m) i j) :
    FitsPanel A m p j (digit A 3) A.raw.zero := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((panelTerm V0 V1 (constAt A 3) (nullAt A) A m).imp (((V0.use (widthNo ht₀ m)).lt (V1.use (widthNo ht₀ m))).imp ((V1.rel V2 (stepIndex m)).imp (panelTerm V0 V2 (constAt A 3) (nullAt A) A m))))
  let τ (n : ℕ) := if n = 0 then p else if n = 1 then i else j
  refine test₀.send ht₀ ?_ τ v l st
  intro σ h l e
  rw [step_std] at e
  change Script.Child m (σ 1) (σ 2) at e
  change Script.width m (σ 0) < Script.width m (σ 1) at l
  have k := panelCheck_iff.mp h
  have t : Script.width m (σ 0) ≤ Seed.last (Script.expr m (σ 1)) := by
    unfold Seed.last;rw [← Script.width];omega
  have b : Script.width m (σ 0) ≤ Script.width m (σ 2) := by
    by_contra! w
    let S := Script.expr m (σ 1)
    let v := Script.width m (σ 2)
    have r : v < S.values.length-1 := by change Script.width m (σ 2) < Script.width m (σ 1) - 1;omega
    have q : (Script.expr m (σ 2)).values[v]? = S.values[v]? := by
      rw [(Script.expr_step e).2]
      exact expandValues_prefix S.values S.legal _ r
    have y : (Script.expr m (σ 2)).values[v]? = none := List.getElem?_eq_none (by exact le_rfl)
    rw [y,List.getElem?_eq_getElem (by omega : v < S.values.length)] at q
    contradiction
  change panelCheck m (σ 0) (σ 2) 3 0
  refine panelCheck_iff.mpr ⟨k.base,b,?_⟩
  intro x a u
  rw [Nat.add_zero,Nat.add_zero,(Script.expr_step e).2,← Seed.signature_fixed (Seed.frozen _ _) (Nat.lt_of_lt_of_le u t)]
  exact k.sign x a u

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
