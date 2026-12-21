import OneYTruth.WeakTR.PortRightBasinTest

/-! The active tail stays a whole basin through every inner step, with all pure deletions allowed. -/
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

theorem Basin.inner (bas : Basin S x a S.values.length)
    (g : Ground S) (l : a < S.values.length)
    (q : (expand S n).values.length+1 = S.values.length ∨ Inside S a) :
    Basin (expand S n) x a (expand S n).values.length := by
  rcases q with q|⟨k,c,z,h⟩|⟨c,z,h⟩
  · have e : (expand S n).values.length = last S := by unfold last;omega
    have r : Basin S x a (last S) := ⟨bas.1,by unfold last;omega,Nat.sub_le _ _,
      fun _ t w => bas.2.2.2 _ t (w.trans_le (Nat.sub_le _ _))⟩
    have u := (r.still (n:=n) le_rfl e.ge).basin r
    rw [e]
    exact u
  · exact bas.cold_inside h g z _
  obtain ⟨_,t⟩ := (g.toShape.lift h).hot_of_pos (bas.root_above z
    ((left_of_hit h).trans_le (Nat.sub_le _ _)))
  exact bas.hot_inside t z _

theorem active_cases (v : whole m j x a (Script.width m j)) (l : a < Script.width m j) :
    withinCut m j a ∨ atRoot m j = some (0,0,x) := by
  rw [withinCut_iff,atRoot_iff (by omega : 0 < Script.width m j)]
  exact (whole_iff.mp v).pays (shape m j)
    (by unfold last;rw [← Script.width];omega) (by unfold last;rw [← Script.width];omega)

theorem active_step (v : whole m j x a (Script.width m j)) (l : a < Script.width m j)
    (st : Child m j q)
    (r : Script.width m q + 1 = Script.width m j ∨ withinCut m j a) :
    whole m q x a (Script.width m q) := by
  rw [whole_iff,Script.width,(expr_step st).2]
  apply (whole_iff.mp v).inner (shape m j) l
  unfold Script.width at r
  rw [(expr_step st).2,withinCut_iff] at r
  exact r

#print axioms active_step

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
