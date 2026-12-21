import OneYTruth.WeakTR.PortRightRefile

/-! The old prefix remains present after any genuine child, even an internal step below a low gate. -/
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
theorem retained_width (m : ℕ) (ι j u : N) (st : B.test (stepIndex m) ι j)
    (wd : (widthNo ht₀ m).app ι = A.raw.S u) :
    ¬ B.test lessIndex ((widthNo ht₀ m).app j) u := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V2.succ A)).imp ((V1.use (widthNo ht₀ m)).lt V2).not))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else u
  refine test₀.send ht₀ ?_ τ st wd
  intro σ e n h
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 2)+1 at n
  change Script.width m (σ 1) < (σ 2) at h
  let S := Script.expr m (σ 0)
  let v := Script.width m (σ 1)
  have l : v < S.values.length-1 := by change Script.width m (σ 1) < Script.width m (σ 0) - 1;omega
  have q : (Script.expr m (σ 1)).values[v]? = S.values[v]? := by
    rw [(Script.expr_step e).2]
    exact expandValues_prefix S.values S.legal _ l
  have b : (Script.expr m (σ 1)).values[v]? = none := List.getElem?_eq_none (by exact le_rfl)
  rw [b,List.getElem?_eq_getElem (by omega : v < S.values.length)] at q
  contradiction

end
omit s [Nonempty R] [Nonempty O] in
theorem frozen_size (st : B.test (stepIndex M) ι₀ ι₁)
    (wd : Register.Later u (width ht₀ A M ι₀)) : Frozen ht₀ M ι₀ ι₁ u := by
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord A).1 _ (full _ _) _ wd.1)
  exact ⟨st,wd,(le_num _ _ _).mpr (retained_width ht₀ A _ _ _ _ st (succ_eq wd))⟩
#print axioms frozen_size

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
