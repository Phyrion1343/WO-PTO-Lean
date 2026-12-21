import OneYTruth.WeakTR.PortRightBasinCopy

/-! An internal ordinary payment keeps the gate string together. Inspect the seam at row zero separately. -/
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

variable (bas : Basin S x a S.values.length)
include bas

theorem Basin.root_above (l : a ≤ y) (u : y < S.values.length) : 0 < ht S y := by
  rcases bas.2.2.2 y l u with ⟨g,_⟩|⟨z,_,e⟩
  · rw [g.height];exact Nat.zero_lt_one
  exact (floor_le (show anc S 0 z y from .direct e)).2

theorem Basin.cold_inside (h : Hit S 0 k c) (g : Ground S) (r : a ≤ c) (n : ℕ) :
    Basin (expand S n) x a (expand S n).values.length := by
  have e := cut_left h
  have m : last S < S.values.length := by unfold last at *;omega
  refine ⟨bas.1,by rw [h.width];exact r.trans (e.le.trans (Nat.le_add_right _ _)),le_rfl,?_⟩
  intro v l t
  obtain ⟨j,y,u,w,rfl⟩ := old_column h t
  have p := (col_bound h r j y).mp l
  have col := Cold.profile h u w
  have leg : (y ≠ c ∨ k = 0 ∨ j = 0) →
      par (expand S n) 0 (column h j y) = (par S 0 y).map (column h j) := by
    rintro (q|q|q)
    · exact Cold.leg h u w (.inl q) 0
    · exact Cold.leg h u w (.inr q) 0
    subst j
    simp only [Cold.col_zero]
    rw [show column h 0 = id from funext (Cold.col_zero h),Option.map_id]
    exact ((frozen S n).rows 0).2 _ w |>.symm
  by_cases d : y ≠ c ∨ k = 0 ∨ j = 0
  · rcases bas.2.2.2 y p (w.trans m) with ⟨t,z⟩|⟨z,q,t⟩
    · exact .inl ⟨⟨col.1.trans t.height,col.2.trans t.tip⟩,by
        rw [leg d,z,Option.map_some,Cold.fixed h (bas.1.trans_le r)]⟩
    exact .inr ⟨_,(col_bound h r j _).mpr q,by rw [leg d,t];rfl⟩
  push Not at d
  obtain ⟨rfl,q,z⟩ := d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  rcases bas.2.2.2 _ (r.trans e.le) m with ⟨t,_⟩|⟨z,l,f⟩
  · have v := g.toShape.high h
    rw [t.height] at v
    omega
  exact .inr ⟨_,(col_bound h r j _).mpr l,by rw [Cold.seam_eq h u (Nat.pos_of_ne_zero q),f];rfl⟩

#print axioms Basin.cold_inside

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
