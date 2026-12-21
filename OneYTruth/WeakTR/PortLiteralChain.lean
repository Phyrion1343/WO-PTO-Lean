import OneYTruth.WeakTR.PortLiteralDescent

/-! Finite genuine work histories used for the C₀ block. Each preparatory step is certified before the two variable choices. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}


inductive WorkPath (m : ℕ) : ℕ → Prop where
  | start : WorkPath m 0
  | next {i j : ℕ} : WorkPath m i → Child m i j → 4 < Script.width m i →
      (Script.digit m j = 0 ∨ withinCut m i 3) → WorkPath m j

theorem WorkPath.advance (p : WorkPath m i) (l : 4 < Script.width m i)
    (k : n = 0 ∨ Inside (expr m i) 3) :
    ∃ j, WorkPath m j ∧ expr m j = expand (expr m i) n := by
  obtain ⟨j,h,d⟩ := choose_native m i n (List.length_pos_iff.mp ((by decide : 0 < 4).trans l))
  exact ⟨j,p.next h l (by rw [d,withinCut_iff]; exact k),by rw [(expr_step h).2,d]⟩

theorem WorkPath.six (p : WorkPath m i) (l : 6 ≤ Script.width m i) :
    ∃ j, WorkPath m j ∧ Script.width m j = 6 ∧ Fixes (expr m i) (expr m j) 6 := by
  induction i using WellFounded.induction (measure (Script.width m)).wf with
  | h i ih =>
    rcases l.eq_or_lt with e|v
    · exact ⟨_,p,e.symm,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
    obtain ⟨j,h,d⟩ := p.advance (by omega) (.inl rfl)
    have f : Script.width m j = Script.width m i - 1 := by
      rw [Script.width,d,zero_width (shape m i) (show 0 < Script.width m i by omega)]
      rfl
    obtain ⟨u,r,t,g⟩ := ih j (show Script.width m j < Script.width m i by omega) h (by omega)
    refine ⟨u,r,t,combine ?_ g (show 6 ≤ last (expr m i) by unfold last;rw [← Script.width];omega) le_rfl⟩
    rw [d]
    exact frozen _ _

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
