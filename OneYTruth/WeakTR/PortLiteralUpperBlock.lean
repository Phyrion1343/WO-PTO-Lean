import OneYTruth.WeakTR.PortLiteralThrees

/-! The upper summand stores the 134 prefix and the protected tail. With only three columns the prefix itself is the intermediate label. -/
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


structure UpperBlock (S : ZeroY.Expr) : Prop where
  basin : Basin S 0 3 S.values.length
  base : BaseCap S 0 1
  four : GateAt S 2
  leg : par S 0 2 = some 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem first_upper (m : ℕ) : UpperBlock (expr m 0) ∧ 3 < Script.width m 0 := by
  rw [Script.width,initial_expr]
  have r : Basin theta 0 3 theta.values.length := by
    refine ⟨by decide,by decide,le_rfl,?_⟩
    intro y l v
    change y < 12 at v
    rcases (show y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨⟨rfl,rfl⟩,rfl⟩
    · exact .inr ⟨3,by decide,rfl⟩
    · exact .inr ⟨4,by decide,rfl⟩
    · exact .inr ⟨5,by decide,rfl⟩
    · exact .inr ⟨3,by decide,rfl⟩
    · exact .inr ⟨7,by decide,rfl⟩
    · exact .inr ⟨8,by decide,rfl⟩
    · exact .inr ⟨9,by decide,rfl⟩
    exact .inr ⟨8,by decide,rfl⟩
  have t := frozen theta m
  have b : BaseCap theta 0 1 := ⟨rfl,rfl,⟨rfl,rfl,rfl,by intros;omega⟩⟩
  have q := (show Seed.Chip theta 2 1 1 1 1 from ⟨rfl,rfl,rfl,by intros;omega⟩).keep t (by decide)
  exact ⟨⟨r.cold_inside theta_hit ground_initial (by decide) m,b.keep t (by decide),
    ⟨q.ht,q.top⟩,q.bottom⟩,by rw [theta_width];omega⟩

theorem UpperBlock.bare (u : UpperBlock S) (w : S.values.length = 3) :
    Inside S 0 ∧ ∀ n, StripLow (expand S n) (expand S n).values.length := by
  have f : last S = 2 := by unfold last;omega
  have h : Hit S 0 0 1 := by
    change BadAt _ 0 0 (last S) 1
    rw [f]
    exact ⟨u.leg,u.four.unit u.leg⟩
  refine ⟨.inl ⟨0,1,by decide,h⟩,?_⟩
  intro n
  have v := h.width n
  rw [w,show 3-1-1=1 by decide,Nat.mul_one] at v
  have a := u.base.keep (frozen S n) (by omega)
  refine Threes.empty ⟨by omega,le_rfl,a.zero,a.head,?_⟩ rfl
  intro y l b
  have t := u.base.cold h (by omega : y-1 ≤ n) (by omega)
  rw [Cold.fixed h (by decide),Cold.move h (le_refl 1),f,show 1+(y-1)*(2-1)=y by omega] at t
  exact t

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
