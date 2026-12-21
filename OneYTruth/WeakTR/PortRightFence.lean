import OneYTruth.WeakTR.PortRightSpan

/-! Transfer the span and separation properties to internal ordinal indices. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rec₀ : Receipt ht₀ M ι₀ K x a e m)
include rec₀
section
omit s [Nonempty R] [Nonempty O]

theorem Receipt.span (l : mem x y) (u : mem y e) :
    OnPath M ι₀ (zero A) x y := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,h,_,p,_⟩ := rec₀
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ u)
  exact ⟨_,_,_,rfl,rfl,rfl,.inr (gate_span ht₀ A _ _ _ _ _ _ h
    ((SetTree.lt_num _ _ _).mp p) ((SetTree.lt_num _ _ _).mp l) ((SetTree.lt_num _ _ _).mp u))⟩

theorem Receipt.fence (l : mem x y) (u : mem y a) (w : mem z (width ht₀ A M ι₀))
    (v : OnPath M ι₀ (zero A) y z) : mem z a := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,h,_,p,_⟩ := rec₀
  obtain ⟨_,_,_,g,rfl,rfl,v⟩ := v
  obtain rfl := SetTree.injective A g
  rcases v with rfl|v
  · exact u
  exact (SetTree.lt_num _ _ _).mpr (gate_fence ht₀ A _ _ _ _ _ _ _ h
    ((SetTree.lt_num _ _ _).mp p) ((SetTree.lt_num _ _ _).mp l)
    ((SetTree.lt_num _ _ _).mp u) ((SetTree.lt_num _ _ _).mp w) v)

theorem Receipt.short (q : Le a y) (v : mem y (width ht₀ A M ι₀))
    (g : Leg M ι₀ (zero A) y x) (st : Stats ht₀ A M ι₀ y b c) : b = tag₁ A := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,h,_,p,_⟩ := rec₀
  obtain ⟨_,rfl,rfl,rfl⟩ := st
  exact congrArg (num A) (after_gate ht₀ A _ _ _ _ _ _ h ((SetTree.lt_num _ _ _).mp p)
    ((le_num _ _ _).mp q) ((SetTree.lt_num _ _ _).mp v) ((leg_num _ _ _ _ _ _).mp g))

theorem Receipt.limit : IsOrd e := rec₀.bounds.2.2.ord (numeral_ord _ _)
theorem Receipt.begin_ord : IsOrd a := member_ord rec₀.limit rec₀.bounds.2.1
theorem Receipt.within : mem a (width ht₀ A M ι₀) :=
  rec₀.bounds.2.2.down (numeral_ord _ _) rec₀.bounds.2.1
end
#print axioms Receipt.fence

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
