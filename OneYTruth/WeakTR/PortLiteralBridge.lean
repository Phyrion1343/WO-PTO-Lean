import OneYTruth.WeakTR.PortLiteralAligned

/-! Two possible translation directions, including k = 0 and 1 in the paper's notation. -/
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


noncomputable def syncEnd (m i v k : ℕ) :=
  (k ≤ 3 ∧ Script.twins m i v k (3-k)) ∨ (3 ≤ k ∧ Script.twins m v i 3 (k-3))

theorem syncEnd.size (u : syncEnd m i v k) :
    k ≤ Script.width m i ∧ Script.width m i+3 = Script.width m v+k := by
  rcases u with ⟨l,g⟩|⟨l,g⟩ <;> obtain ⟨r,t,_⟩ := g <;> omega

theorem link_patterns (r : Pattern (expr m i) k k n) (h : Pattern (expr m v) 3 k n) :
    syncEnd m i v k := by
  rcases le_total k 3 with l|l
  · exact .inl ⟨l,twins_iff.mpr (r.transport (by rwa [Nat.add_sub_of_le l]))⟩
  exact .inr ⟨l,twins_iff.mpr (h.transport (by rwa [Nat.add_sub_of_le l]))⟩

def LegalWork (m i j : ℕ) := Child m i j ∧ 4 < Script.width m i ∧
  (Script.digit m j = 0 ∨ withinCut m i 3)

theorem grow_twice (v₀ : CSeed (expr m v)) (h : Threes (expr m i) (k+1))
    (w : Script.width m i = k+1) (l : 0 < k)
    (p : Child m i q) (n : 0 < Script.digit m q) :
    ∃ b c, LegalWork m v b ∧ LegalWork m b c ∧ syncEnd m q c k := by
  obtain ⟨f,r⟩ := v₀.grow (k-1)
  rw [Nat.sub_add_cancel l] at r
  have y : Script.width m v = 6 := v₀.size
  obtain ⟨b,t,d⟩ := choose_native m v (k-1)
    (List.length_pos_iff.mp (show 0 < Script.width m v by omega))
  have e : Fives (expr m b) k := by rw [(expr_step t).2,d];exact r
  have a := e.ends
  have z : 4 < Script.width m b := by unfold last at a; unfold Script.width; omega
  obtain ⟨c,u,g⟩ := choose_native m b (Script.digit m q-1)
    (List.length_pos_iff.mp (show 0 < Script.width m b by omega))
  refine ⟨b,c,⟨t,by omega,.inr (withinCut_iff.mpr f)⟩,
    ⟨u,z,.inr (withinCut_iff.mpr (.inr ⟨3,le_rfl,e.heats.hit⟩))⟩,
    link_patterns (n:=Script.digit m q-1) ?_ ?_⟩
  · have o := h.pattern l w (Script.digit m q-1)
    rw [Nat.sub_add_cancel n] at o
    rw [(expr_step p).2];exact o
  rw [(expr_step u).2,g];exact e.pattern _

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
