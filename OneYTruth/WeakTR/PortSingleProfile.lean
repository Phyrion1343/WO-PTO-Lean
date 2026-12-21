import OneYTruth.WeakTR.PortSingleGood

/-! In the one-group case include column 3 in the tree. The auxiliary first position lets a height-one root carry an ordinary word. -/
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

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
/-- Position 1 repeats the first edge. Positions 2, 3, ... read physical rows 1, 2, ... . -/
def Level (i j : Obj A) :=
  mem (zero A) i ∧ (Register.Later i j ∨ i = tag₁ A ∧ j = tag₁ A)

/-- A first-row payment uses position 1. All other payments use their shifted row. -/
def Boundary (i j : Obj A) :=
  (i = tag₁ A ∧ j = tag₁ A) ∨ (mem (tag₁ A) i ∧ Register.Later i j)

def ChildOf (D : Class₂ A) (p i y : Obj A) :=
  (RootAt p i ∧ y = zero A) ∨ ∃ j, lookup p i j ∧ D j y

def RealRow (D : Class₂ A) (M : ℕ) (ι : N) (x a r z : Obj A) :=
  (z = head A ∧ a = tag₁ A ∧ r = tag₁ A ∧ x = slot A 3) ∨
  ∃ j y i, z = Addr j ∧ D j y ∧ Level i r ∧ Leg M ι i x y

def ReadColumn (M : ℕ) (ι : N) (D : Class₂ A) (f l i x : Obj A) :=
  ∃ w a v, lookup f i w ∧ Word (zero A) a w ∧
    Stats ht₀ A M ι x a v ∧ TopTag l i v ∧
    ∀ r z, AtPos w r z → RealRow D M ι x a r z

structure Matches (M : ℕ) (ι : N) (D : Class₂ A) (d p f l : Obj A) : Prop where
  frm : Frame d p f l
  single : Single D
  ends : ∀ {i x}, D i x → mem i d ∧ Le (slot A 3) x ∧ mem x (width ht₀ A M ι)
  all : ∀ i, mem i d → ∃ x, D i x
  order : ∀ {i j x y}, D i x → D j y → (mem i j ↔ mem x y)
  bottom : ∀ {i x y}, D i x → (Leg M ι (zero A) x y ↔ ChildOf D p i y)
  rows : ∀ {i x}, D i x → ReadColumn ht₀ M ι D f l i x


variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

section
omit s [Nonempty R] [Nonempty O]
theorem Matches.ordinary (u : Ordinary l₀ i) : Kind l₀ i (normal A) := by
  rcases u with k|k
  · exact k
  obtain ⟨_,a⟩ := k
  obtain ⟨_,p⟩ := mt₀.all _ (mt₀.frm.data.domain a)
  obtain ⟨_,_,_,_,_,_,b,_⟩ := mt₀.rows p
  have u : Kind l₀ i (solid A) := ⟨_,a⟩
  rcases b with ⟨n|n,_⟩|⟨q,_⟩
  · exact n
  · exact (Ordinary.off_exit mt₀.frm.data.single (.inr u) n rfl).elim
  exact (Ordinary.off_chip mt₀.frm.data.single (.inr u) q rfl).elim

theorem Matches.inj (a : D i x) (b : D j x) : i = j := by
  rcases SetTree.Build.compare _ _ (member_ord mt₀.frm.tree.ord (mt₀.ends a).1)
      (member_ord mt₀.frm.tree.ord (mt₀.ends b).1) with l|l|l
  · exact (SetTree.irrefl _ ((mt₀.order a b).mp l)).elim
  · exact l
  exact (SetTree.irrefl _ ((mt₀.order b a).mp l)).elim


theorem Matches.visible (q : D i y) : IsOrd y := member_ord (numeral_ord _ _) (mt₀.ends q).2.2

theorem Matches.over_base (q : D i y) : mem (zero A) y :=
  (mt₀.ends q).2.1.down (mt₀.visible q) ((slot_lt A 0 3).mpr (by decide))

theorem Matches.at_real (t : D i x) (p : Link f r i j) :
    ∃ y a, D j y ∧ Level a r ∧ Leg M ι₀ a x y := by
  obtain ⟨_,_,_,c,_,_,_,v⟩ := mt₀.rows t
  rcases v _ _ ((Link.address mt₀.frm.words c).mp p) with ⟨e,_⟩|⟨_,_,_,e,q,h,k⟩
  · exact (tag₀₂ A (pair_split e).1).elim
  obtain rfl := (pair_split e).2
  exact ⟨_,_,q,h,k⟩
end


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
