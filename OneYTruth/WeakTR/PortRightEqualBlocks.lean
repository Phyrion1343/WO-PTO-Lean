import OneYTruth.WeakTR.PortRightRootTail

/-! At a payment from b in row zero the new copies form a string of sibling gates at the old parent of b. -/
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

theorem copied_blocks (h : Hit S 0 0 c) (f : GateAt S c)
    (q : par S 0 c = some p) (n : ℕ) :
    Basin (expand S n) p (last S) (expand S n).values.length := by
  have l := cut_left h
  have u := (show anc S 0 p c from .direct q).lt
  have w : last S < S.values.length := by unfold last at *;omega
  have r : anc S 0 c (last S) := .direct h.1
  refine ⟨u.trans l,by rw [h.width];exact Nat.le_add_right _ _,le_rfl,?_⟩
  intro v a b
  obtain ⟨j,y,g,z,rfl⟩ := old_column h b
  have o : c ≤ y := by
    by_contra! e
    rw [Cold.fixed h e] at a
    omega
  cases j with
  | zero =>
    rw [Cold.col_zero] at a
    omega
  | succ j =>
    have reach {y : ℕ} (b : c ≤ y) :
        last S ≤ column h (j+1) y := by
      rw [Cold.move h b,Nat.succ_mul]
      omega
    rcases o.eq_or_lt with rfl|e
    · have k := Cold.profile h g l
      exact .inl ⟨⟨k.1.trans f.height,k.2.trans f.tip⟩,by
        rw [Cold.leg h g l (.inr rfl) 0,q,Option.map_some,Cold.fixed h u]⟩
    have t := Seed.between r e z
    obtain ⟨i,d⟩ := (level (word S) 0).parent_exists 0 _ (floor_le t).2
    change par S 0 y = some i at d
    have m : c ≤ i := not_lt.mp (fun v => no_through d v t)
    exact .inr ⟨_,reach m,by rw [Cold.leg h g z (.inr rfl) 0,d];rfl⟩

#print axioms copied_blocks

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
