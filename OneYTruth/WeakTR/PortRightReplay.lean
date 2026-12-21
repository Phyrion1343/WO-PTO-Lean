import OneYTruth.WeakTR.PortRightWorkRank

/-! In a nonempty normalized gate history, replay internal moves and actual deletion, retaining 1342. -/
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
omit s [Nonempty N] [Nonempty R] [Nonempty O]
open Seed Script in
theorem replay_work {m i j b q : ℕ} (u : twins m i j 3 b) (d : Child m j q)
    (v : 4 < Script.width m i)
    (r : Script.width m q+1 = Script.width m j ∨ withinCut m j (3+b)) :
    ∃ p, Child m i p ∧ (Script.digit m p = 0 ∨ withinCut m i 3) ∧ twins m p q 3 b := by
  have y := twins_iff.mp u
  have g := (expr_step d).2
  have w : 3+b < Script.width m j := by rw [u.2.1];omega
  have ne := List.length_pos_iff.mp (show 0 < Script.width m i by omega)
  rcases r with e|e
  · obtain ⟨p,c,f⟩ := choose_native m i 0 ne
    refine ⟨p,c,.inl f,twins_iff.mpr ?_⟩
    unfold Script.width at e
    rw [g] at e
    rw [(expr_step c).2,f,g,erase_eq (shape m j) w e]
    have h := zero_width (shape m i) (by change 0 < Script.width m i;omega)
    have k := zero_width (shape m j) ((Nat.zero_le _).trans_lt w)
    have m₀ := y.size
    unfold Script.width at v
    refine ⟨by rw [h]; unfold last;omega,by rw [h,k];unfold last;omega,?_⟩
    intro x l n
    rw [h] at n
    exact y.before l n 0
  obtain ⟨p,c,f⟩ := choose_native m i (Script.digit m q) ne
  have a := y.reverse_inside (shape m i) (shape m j) (withinCut_iff.mp e)
  refine ⟨p,c,.inr (withinCut_iff.mpr a),twins_iff.mpr ?_⟩
  rw [(expr_step c).2,f,g]
  exact y.next (shape m i) (shape m j) a _
end
#print axioms replay_work

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
