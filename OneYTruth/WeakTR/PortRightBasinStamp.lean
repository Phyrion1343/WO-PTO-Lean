import OneYTruth.WeakTR.PortRightDeltaReceipt

/-! Choose the frozen, ordinary, or hot imprint of a complete hidden string for an actual history edge. -/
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

theorem imprint_child (st : Child m i j) (wd : Script.width m i = t+1)
    (pay : atRoot m i = some (K,r,c))
    (kind : K = 0 ∨ K = 1 ∧ r = 0 ∧ 0 < atHeight m i c)
    (v : whole m i x a b) (l : c < a) (q : b ≤ t) (rep : k ≤ Script.digit m j) :
    Imprint (expr m i) (expr m j) x a b (k*(t-c)) (relocate m i k) := by
  have h := (atRoot_iff (by omega : 0 < Script.width m i)).mp pay
  have e := left_of_hit h
  have t' : t = last (expr m i) := by unfold last;rw [← Script.width,wd];omega
  subst t
  have aux := whole_iff.mp v
  have y : c < Script.width m i := (left_of_hit h).trans_le (Nat.sub_le _ _)
  rw [(expr_step st).2]
  rcases (shape m i).toShape.classify (List.length_pos_iff.mp (show 0 < Script.width m i by omega)) with
    g|⟨u,z,p,_⟩|⟨z,H,p,h'⟩|⟨z,_,_,d,h'⟩
  · have d : anc (expr m i) 0 c (last (expr m i)) := by
      rcases kind with rfl|⟨rfl,rfl,_⟩
      · exact down (show anc (expr m i) r c (last (expr m i)) from .direct h.1) (Nat.zero_le _)
      exact down ((shape m i).toShape.lift h).spine (Nat.zero_le _)
    obtain ⟨y,t⟩ := (level (word (expr m i)) 0).parent_exists 0 _ (floor_le d).2
    rw [show par (expr m i) 0 (last (expr m i)) = some y from t] at g
    contradiction
  · have z' := h.search.symm.trans p.search
    cases z'
    rw [show relocate m i k = column p k from funext (relocate_eq p k)]
    exact aux.cold p q l rep
  · have z' := h.search.symm.trans h'.hit.search
    cases z'
    rw [show relocate m i k = column h'.hit k from funext (relocate_eq h'.hit k)]
    exact aux.hot h' q l rep
  have z' := h.search.symm.trans h'.search
  cases z'
  have w := (kind.resolve_left (by decide)).2.2
  rw [atHeight_eq y] at w
  have b₀ := ((shape m i).toShape.lift h').tall
  have b₁ := d.ht
  omega
#print axioms imprint_child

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
