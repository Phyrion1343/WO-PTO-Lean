import OneYTruth.WeakTR.PortRightOneBlock

/-! Definability of the visible column observations, uniformly in the real history index. -/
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
theorem stats_def (M : ℕ) (i₀ : Known B Γ n)
    (x₀ : Shown B Γ p) (u₀ : Shown B Γ q) (v₀ : Shown B Γ l) :
    Defined B Γ (fun z => Stats ht₀ A M (n z) (p z) (q z) (l z)) := by
  refine Defined.exN ?_
  intro Y Δ π h i r
  have k := (i₀.comp h).pair A (plain s r)
  exact (Defined.arithmetic s ((Expr.num A r).eq (x₀.comp (h.ground B)))).and
    (((k.apply (heightNo ht₀ M).value).num_eq s (u₀.comp (h.ground B))).and
      ((k.apply (topNo ht₀ M).value).num_eq s (v₀.comp (h.ground B))))

theorem leg_def (M : ℕ) (i₀ : Known B Γ n)
    (r₀ : Shown B Γ p) (x₀ : Shown B Γ q) (y₀ : Shown B Γ l) :
    Defined B Γ (fun z => Leg M (n z) (p z) (q z) (l z)) := by
  refine Defined.exN ?_
  intro Y Δ π h a r
  refine Defined.exN ?_
  intro Z Θ ρ j i t
  refine Defined.exN ?_
  intro Y1 C1 π1 k v u
  let H := h.trans (j.trans k)
  have L := plain s (k.num (j.num r))
  have T := plain s (k.num t)
  have V := plain s u
  exact (L.num_eq s (r₀.comp (H.ground B))).and ((T.num_eq s (x₀.comp (H.ground B))).and
    ((V.num_eq s (y₀.comp (H.ground B))).and
      (((i₀.comp H).pair A L).test (T.pair A V) (familyIndex M))))

theorem ground_base_def (M : ℕ) (A : Numbers B) (i₀ : Known B Γ n) :
    Defined B Γ (fun z => GroundBase (ht₀:=ht₀) A M (n z)) :=
  (stats_def s ht₀ M i₀ (.const _ _) (.const _ _) (.const _ _)).and
    (leg_def s M i₀ (.const _ _) (.const _ _) (.const _ _))

#print axioms ground_base_def

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
