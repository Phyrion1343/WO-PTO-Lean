import OneYTruth.WeakTR.PortLiteralSameLevel

/-! Test the base of a lower summand, with the singleton and the nonempty string of threes separated. -/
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

theorem pure_cases (m : ℕ) (i : N) (a : B.test (cleanIndex m) i ((widthNo ht₀ m).app i)) :
    ((widthNo ht₀ m).app i = digit A 1 ∧ (heightNo ht₀ m).eval A i A.raw.zero = A.raw.zero) ∨
    ∃ k, (widthNo ht₀ m).app i = A.raw.S k ∧ B.test lessIndex A.raw.zero k ∧
      B.test lessIndex A.raw.zero ((widthNo ht₀ m).app i) ∧ B.test (withinIndex m) i A.raw.zero := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let test₀ := ((V0.rel (V0.use (widthNo ht₀ m)) (cleanIndex m)).imp ((((V0.use (widthNo ht₀ m)).eq (constAt A 1)).and ((V0.call (nullAt A) (heightNo ht₀ m) A).eq (nullAt A))).or ((((V0.use (widthNo ht₀ m)).eq (V1.succ A)).and (((nullAt A).lt V1).and (((nullAt A).lt (V0.use (widthNo ht₀ m))).and (V0.rel (nullAt A) (withinIndex m))))).ex 1)))
  let τ (n : ℕ) := if n = 0 then i else A.raw.zero
  refine test₀.send ht₀ ?_ τ a
  intro σ h
  rw [clean_std] at h
  rw [within_std]
  change clean m (σ 0) (Script.width m (σ 0)) at h
  have p := h.1.1
  rcases (show 1 ≤ Script.width m (σ 0) from p).eq_or_lt with e|e
  · exact .inl ⟨e.symm,h.2.1⟩
  have w : Script.width m (σ 0) = (Script.width m (σ 0) - 1)+1 := by omega
  rw [w] at h
  have lk : 0 < Script.width m (σ 0) - 1 := Nat.sub_pos_of_lt e
  exact .inr ⟨_,w,lk,p,(three_step h w lk).1⟩

theorem pure_step (m : ℕ) (i q k : N) (a : B.test (cleanIndex m) i (A.raw.S k))
    (w : (widthNo ht₀ m).app i = A.raw.S k) (l : B.test lessIndex A.raw.zero k)
    (p : B.test (stepIndex m) i q) :
    B.test (cleanIndex m) q k ∧
      ((widthNo ht₀ m).app q = k ∨ B.test lessIndex k ((widthNo ht₀ m).app q) ∧
        B.test lessIndex A.raw.zero ((countNo ht₀ m).app q)) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((V0.rel (V2.succ A) (cleanIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V2.succ A)).imp (((nullAt A).lt V2).imp ((V0.rel V1 (stepIndex m)).imp ((V1.rel V2 (cleanIndex m)).and (((V1.use (widthNo ht₀ m)).eq V2).or ((V2.lt (V1.use (widthNo ht₀ m))).and ((nullAt A).lt (V1.use (countNo ht₀ m))))))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then q else k
  refine test₀.send ht₀ ?_ τ a w l p
  intro σ a w l p
  rw [step_std] at p
  rw [clean_std] at a ⊢
  exact (three_step a w l).2 _ p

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
