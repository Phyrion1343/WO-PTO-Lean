import OneYTruth.WeakTR.PortRightHeld

/-! Fix the actual prefix through the seventh column during the work-tree simulation. -/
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

def Anchored (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (M : ℕ) (p i : N) :=
  GroundBase (ht₀:=ht₀) A M i ∧ Le (slot A 7) (width ht₀ A M i) ∧
    FitsPanel A M p i (digit A 3) A.raw.zero

omit s [Nonempty R] [Nonempty O] in
theorem Anchored.keep (p : Anchored ht₀ A M ι₂ ι₀)
    (w : width ht₀ A M ι₂ = slot A 7)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (l : mem (slot A 7) (width ht₀ A M ι₀)) :
    Anchored ht₀ A M ι₂ ι₁ := by
  have h : Le (slot A 7) u := fr.fin.2 _ l
  have a := member_ord (numeral_ord _ _) fr.fin.1
  have v : mem (width ht₀ A M ι₂) (width ht₀ A M ι₀) := by rw [w]; exact l
  exact ⟨p.1.keep fr (h.down a ((slot_lt _ 3 7).mpr (by decide))),h.chain fr.bound
    (numeral_ord _ _),frozen_panel ht₀ A _ _ _ _ p.2.2 ((SetTree.lt_num _ _ _).mp v) fr.step⟩

theorem anchored_def (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (A : Numbers B)
    (i : N) (v : Known B Γ n) :
    Defined B Γ (fun z => Anchored ht₀ A M i (n z)) := by
  refine (ground_base_def s ht₀ M A v).and (Defined.and ?_ ?_)
  · refine (v.apply (widthNo ht₀ M)).use (P:=fun _ j => Le (slot A 7) (num A j)) ?_
    intro Y Δ π h j u
    exact le_def s (.const _ _) (Expr.num A u)
  exact ((plain s (Term.const _)).pair A v).test
    ((plain s (Term.const _)).pair A (plain s (Term.const _))) (panelIndex M)
#print axioms Anchored.keep
#print axioms anchored_def
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
