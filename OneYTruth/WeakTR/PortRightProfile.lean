import OneYTruth.WeakTR.PortRightLeg

/-! The root of each exposed subtree has bottom parent b. A genuine outside positive leg is always at the only position of its word. -/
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

def ChildOf (D : Class₂ A) (p i y : Obj A) :=
  (RootAt p i ∧ y = slot A 3) ∨ ∃ j, lookup p i j ∧ D j y

def RealRow (D : Class₂ A) (M : ℕ) (ι : N) (x a r z : Obj A) :=
  (z = head A ∧ a = tag₁ A ∧ r = tag₁ A ∧ Leg M ι r x (slot A 3)) ∨
  ∃ j y, z = Addr j ∧ D j y ∧ Leg M ι r x y

def TopTag (l i v : Obj A) :=
  ((Kind l i (normal A) ∨ Kind l i (exitT A)) ∧ v = tag₁ A) ∨
  (Chip l i ∧ v = slot A 2)

def ReadColumn (M : ℕ) (ι : N) (D : Class₂ A) (f l i x : Obj A) :=
  ∃ w a b v, lookup f i w ∧ Word (zero A) a w ∧ Register.Later a b ∧
    Stats ht₀ A M ι x b v ∧ TopTag l i v ∧
    ∀ r z, AtPos w r z → RealRow D M ι x a r z

structure Matches (M : ℕ) (ι : N) (D : Class₂ A) (d p f l : Obj A) : Prop where
  frm : Frame d p f l
  single : Single D
  ends : ∀ {i x}, D i x → mem i d ∧ Le (slot A 7) x ∧ mem x (width ht₀ A M ι)
  all : ∀ i, mem i d → ∃ x, D i x
  order : ∀ {i j x y}, D i x → D j y → (mem i j ↔ mem x y)
  bottom : ∀ {i x y}, D i x → (Leg M ι (zero A) x y ↔ ChildOf D p i y)
  rows : ∀ {i x}, D i x → ReadColumn ht₀ M ι D f l i x

def AtStart (A : Numbers B) (M : ℕ) (i x : Obj A) :=
  ∃ j : ℕ, j < length (M+1) ∧ i = slot A j ∧ x = slot A (7+j)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AtStart.zero (A : Numbers B) (M : ℕ) : AtStart A M (zero A) (slot A 7) :=
  ⟨0,Nat.succ_pos _,rfl,rfl⟩

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
