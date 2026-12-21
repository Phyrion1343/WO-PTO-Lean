import OneYTruth.WeakTR.PortRightSide

/-! Zero cuts also retain the leg from the root 2 to the initial 1, which lies outside the panel. -/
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

theorem native_stem (v : 4 ≤ n) (w : n ≤ Script.width m i) :
    ∃ p, Script.width m p = n ∧ panelCheck m p i 3 0 ∧
      atHeight m p 3 = atHeight m i 3 ∧ atTop m p 3 = atTop m i 3 ∧
      atPar m p 0 3 = atPar m i 0 3 := by
  suffices ∀ j, panelCheck m j i 3 0 → atHeight m j 3 = atHeight m i 3 → atTop m j 3 = atTop m i 3 → atPar m j 0 3 = atPar m i 0 3 → n ≤ Script.width m j →
      ∃ p, Script.width m p = n ∧ panelCheck m p i 3 0 ∧
      atHeight m p 3 = atHeight m i 3 ∧ atTop m p 3 = atTop m i 3 ∧
      atPar m p 0 3 = atPar m i 0 3 from
    this i ⟨by omega,by omega,fun y _ => .inr ⟨rfl,rfl,fun _ _ => rfl⟩⟩ rfl rfl rfl w
  intro j h hj tj pj t
  induction j using WellFounded.induction (measure (Script.width m)).wf with
  | h j ih =>
    rcases t.eq_or_lt with e|l
    · exact ⟨_,e.symm,h,hj,tj,pj⟩
    obtain ⟨p,k,z⟩ := choose_native m j 0
      (List.length_pos_iff.mp (show 0 < Script.width m j by omega))
    obtain ⟨a,b⟩ := shorter_panel h (by omega) k z
    refine ih p (show Script.width m p < Script.width m j by omega) a ?_ ?_ ?_ (by omega)
    all_goals
      have b₀ : 3 < Script.width m p := by omega
      have d : 3 < Script.width m j := by omega
      have x : 3 < Seed.last (expr m j) := by unfold Seed.last; rw [← Script.width]; omega
      have f := frozen (expr m j) (Script.digit m p)
    · rw [← hj,atHeight_eq b₀,atHeight_eq d,(expr_step k).2]
      exact (f.height x).symm
    · rw [← tj,atTop_eq b₀,atTop_eq d,(expr_step k).2]
      exact (f.topValue x).symm
    · rw [← pj,atPar_eq b₀,atPar_eq d,(expr_step k).2]
      exact ((f.rows _).2 _ x).symm


#print axioms native_stem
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
