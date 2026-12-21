import OneYTruth.WeakTR.PortRightLocalCells

/-! The literal first branch and its state after removal of the final 10. -/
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
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

def SideCell (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (M : ℕ)
    (ι : N) (x y t : Obj A) :=
  Stats ht₀ A M ι x (slot A 2) t ∧ Leg M ι (zero A) x y ∧ Leg M ι (tag₁ A) x (slot A 3)

def SidePair (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (M : ℕ) (ι : N) :=
  SideCell ht₀ A M ι (slot A 4) (slot A 3) (slot A 2) ∧
    SideCell ht₀ A M ι (slot A 5) (slot A 4) (slot A 2)

omit s [Nonempty R] [Nonempty O] in
theorem SideCell.keep (p : SideCell ht₀ A M ι₀ x y v)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (l : mem x u) : SideCell ht₀ A M ι₁ x y v :=
  ⟨fr.stats l p.1,(fr.leg l).mp p.2.1,(fr.leg l).mp p.2.2⟩

omit s [Nonempty R] [Nonempty O] in
theorem side_cell (p : FitsPanel A M ι₀ A.raw.zero (digit A 3) A.raw.zero)
    {ix iy it : ℕ} (e : Seed.Chip (Seed.F M) ix 2 it iy 3)
    (l : 3 ≤ ix) (k : 3 ≤ iy) (h : mem (slot A ix) (width ht₀ A M ι₀))
    (b : ix < (Seed.F M).values.length) :
    SideCell ht₀ A M ι₀ (slot A ix) (slot A iy) (slot A it) := by
  have t := (le_num A _ _).mp ((Local.Diagram.slot_le A 3 ix).mpr l)
  have f := (SetTree.lt_num _ _ _).mp h
  have ⟨r,w⟩ := panel_stats ht₀ A _ _ _ _ p t f
  obtain ⟨_,a,u,v⟩ := chip_stats ht₀ A e b
  obtain rfl := SetTree.injective A a
  refine ⟨⟨_,rfl,(congrArg _ r).trans u,(congrArg _ w).trans v⟩,?_,?_⟩
  · apply (leg_num _ _ _ _ _ _).mpr
    refine panel_leg ht₀ A _ _ _ _ _ _ p t ((le_num A _ _).mp ((Local.Diagram.slot_le A _ _).mpr k))
      f ?_ ((leg_num _ _ _ _ _ _).mp (chip_base ht₀ A e b))
    rw [SetTree.injective A u]
    exact (SetTree.lt_num _ _ _).mp ((slot_lt A 0 2).mpr (by decide))
  · apply (leg_num _ _ _ _ _ _).mpr
    refine panel_leg ht₀ A _ _ _ _ _ _ p t ((le_num A _ _).mp (.inr rfl)) f ?_
      ((leg_num _ _ _ _ _ _).mp (chip_leg ht₀ A e b (z_one A) (slot_next A 1).1))
    rw [SetTree.injective A u]
    exact (SetTree.lt_num _ _ _).mp (slot_next A 1).1
#print axioms side_cell

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
