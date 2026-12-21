import OneYTruth.WeakTR.PortRightInput

/-! Natural rows in the actual mountain, interpreted as finite ordinals of the model. -/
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

noncomputable def width (A : Numbers B) (M : ℕ) (ι : N) :=
  num A ((widthNo ht₀ M).app ι)

def Stats (A : Numbers B) (M : ℕ) (ι : N) (x u v : Obj A) :=
  ∃ i, num A i = x ∧ num A ((heightNo ht₀ M).eval A ι i) = u ∧
    num A ((topNo ht₀ M).eval A ι i) = v

def Leg (M : ℕ) (ι : N) (r x y : Obj A) :=
  ∃ a i j, num A a = r ∧ num A i = x ∧ num A j = y ∧ Parent A M ι a i j

section
omit s [Nonempty R] [Nonempty O]
variable (A : Numbers B)

theorem width_initial (m : ℕ) : width ht₀ A m A.raw.zero = slot A (7 + length (m+1)) :=
  first_width ht₀ A m

theorem init_stats {m i : ℕ} (n : i < (Seed.F m).values.length) :
    Stats ht₀ A m A.raw.zero (slot A i) (slot A (Seed.ht (Seed.F m) i))
      (slot A (Seed.top (Seed.F m) i)) := by
  obtain ⟨u,v⟩ := initial_values ht₀ A n
  exact ⟨_,rfl,congrArg (num A) u,congrArg (num A) v⟩

include ht₀ in
theorem init_leg {m i r j : ℕ} (n : i < (Seed.F m).values.length)
    (p : Seed.par (Seed.F m) r i = some j) :
    Leg m A.raw.zero (slot A r) (slot A i) (slot A j) :=
  ⟨_,_,_,rfl,rfl,rfl,initial_edge ht₀ A n p⟩

end

section
omit s [Nonempty R] [Nonempty O]
theorem Stats.unique (p : Stats ht₀ A M ι₀ x i j) (q : Stats ht₀ A M ι₀ x a b) :
    i = a ∧ j = b := by
  obtain ⟨_,rfl,rfl,rfl⟩ := p
  obtain ⟨_,k,rfl,rfl⟩ := q
  obtain rfl := SetTree.injective A k
  exact ⟨rfl,rfl⟩

omit [Nonempty N] in
theorem leg_num (A : Numbers B) (m : ℕ) (ι a i j : N) :
    Leg m ι (num A a) (num A i) (num A j) ↔ Parent A m ι a i j := by
  constructor
  · rintro ⟨_,_,_,u,v,w,r⟩
    obtain rfl := SetTree.injective A u
    obtain rfl := SetTree.injective A v
    obtain rfl := SetTree.injective A w
    exact r
  exact fun r => ⟨_,_,_,rfl,rfl,rfl,r⟩
end

#print axioms init_leg
#print axioms init_stats

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
