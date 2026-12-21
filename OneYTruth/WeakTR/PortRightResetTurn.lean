import OneYTruth.WeakTR.PortRightAppendMark

/-! An external payment either writes an ordinary visible mark or leaves precisely the special suffix at b. -/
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
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.reset_turn (low : WRel D) (tab : WRel J) (book : Ledger ht₀ M t K)
    (last : D u u') (tip : Register.Later u' (width ht₀ A M ι₀))
    (step : Cheapest ht₀ A M ι₀ ι₁) (pos : mem (zero A) (count ht₀ A M ι₁))
    (base : Stats ht₀ A M ι₀ (slot A 3) (tag₁ A) (tag₁ A))
    (r : ResetAt (tag₂ A) f l₀ u)
    (g : Payment M ι₀ (zero A) (tag₁ A) (slot A 3)) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) ∨
      ∃ m, Receipt ht₀ M ι₁ K (slot A 3) u' (width ht₀ A M ι₁) m := by
  have br := bd.clean s low last tip
  by_cases k : ∃ i, lookup p₀ u i
  · obtain ⟨i,ed⟩ := k
    obtain ⟨_,h⟩ := bd.mt.all _ (bd.mt.frm.tree.inside _ _ br.1.1 ed)
    have leg := (bd.mt.bottom last).mpr (.inr ⟨_,ed,h⟩)
    obtain ⟨_,rec₀⟩ := step.receipt s book pos tip g base leg
    have fr := frozen_size ht₀ step.1.1 tip
    obtain ⟨_,mv,⟨_,_,_,rfl,_,_,lab⟩,_,_,_,_,eq,tgt⟩ := bd.mt.delta s last fr br r rec₀.cost.1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
    exact .inl ⟨_,mv,_,_,_,_,_,_,trim_low s low _,refile_low s tab _ _ _,rfl,tgt,
      bd.install s low last fr ed h lab tgt.frm rec₀⟩
  have leg : Leg M ι₀ (zero A) u' (slot A 3) :=
    (bd.mt.bottom last).mpr (.inl ⟨fun i h => k ⟨i,h⟩,rfl⟩)
  exact .inr (step.receipt s book pos tip g base leg)
#print axioms Board.reset_turn

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
