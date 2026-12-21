import OneYTruth.WeakTR.PortRightExtraBlocks

/-! The evidence for a charged gate string is an internal predicate, with the history number as a free numerical variable. -/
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
theorem receipt_def (M : ℕ) (bk : WRel K) (i₀ : Known B Γ n)
    (x₀ : Shown B Γ p) (a₀ : Shown B Γ q) (e₀ : Shown B Γ l) (m₀ : Shown B Γ α) :
    Defined B Γ (fun z => Receipt ht₀ M (n z) K (p z) (q z) (l z) (α z)) := by
  refine Defined.exN ?_
  intro Y Δ π h i r
  refine Defined.exN ?_
  intro Z Θ ρ j b t
  refine Defined.exN ?_
  intro Y1 C1 π1 k v u
  refine exObj s ?_
  intro Y2 C2 π2 g w d
  let H := (h.trans j).trans (k.trans g)
  let G := H.ground B
  have I := plain s (g.num (k.num (j.num r)))
  have V := plain s (g.num u)
  have T := plain s (g.num (k.num t))
  have X₀ := i₀.comp H
  have B₀ := plain s (Γ:=C2) (Term.const (digit A 3))
  have L := ((B₀.pair A T).apply (addNo ht₀).value)
  have R₀ := (((I.apply (widthNo ht₀ M)).pair A T).apply (addNo ht₀).value)
  exact (V.num_eq s (x₀.comp G)).and ((L.num_eq s (a₀.comp G)).and
    ((R₀.num_eq s (e₀.comp G)).and (((X₀.pair A V).test (L.pair A R₀) (basinIndex M)).and
      (((I.pair A X₀).test (B₀.pair A T) (panelIndex M)).and
        ((Defined.arithmetic s ((a₀.comp G).mem (e₀.comp G))).and
          ((bk (Expr.num A (g.num (k.num (j.num r)))) d).and
           (plus_low s (.const _ _) d (m₀.comp G))))))))

#print axioms receipt_def

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
