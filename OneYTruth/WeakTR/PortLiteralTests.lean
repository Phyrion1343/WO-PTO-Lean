import OneYTruth.WeakTR.PortLiteralLowerStep

/-! Primitive recursive tests of the two lower block conditions. -/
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


variable {α : Type} [Primcodable α]
theorem clean_pr (m : ℕ) : PrimrecRel (clean m) := by
  have i := @Primrec.fst ℕ ℕ _ _
  have k := @Primrec.snd ℕ ℕ _ _
  have z := Primrec.const (α := ℕ × ℕ) 0
  refine (whole_pr m i z k ((width_pr m).comp i)).and
    ((Primrec.eq.comp ((atHeight_pr m).comp i z) z).and
    ((Primrec.eq.comp ((atTop_pr m).comp i z) (Primrec.const 1)).and (all_lt_pr k ?_)))
  have y := @Primrec.snd (ℕ × ℕ) ℕ _ _
  have j := i.comp (@Primrec.fst (ℕ × ℕ) ℕ _ _)
  exact (Primrec.eq.comp y (Primrec.const 0)).or
    ((Primrec.eq.comp ((atHeight_pr m).comp j y) (Primrec.const 1)).and
    ((Primrec.eq.comp ((atTop_pr m).comp j y) (Primrec.const 2)).and
      (Primrec.eq.comp (atPar_pr m j (Primrec.const 0) y) (Primrec.const (some 0)))))

noncomputable def syncCode (m z k : ℕ) := syncEnd m z.unpair.1 z.unpair.2 k

theorem syncCode_pr (m : ℕ) : PrimrecRel (syncCode m) := by
  have t := Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have i := Primrec.fst.comp t
  have v := Primrec.snd.comp t
  have k := @Primrec.snd ℕ ℕ _ _
  have b := Primrec.const (α := ℕ × ℕ) 3
  exact ((Primrec.nat_le.comp k b).and (twins_pr m i v k (Primrec.nat_sub.comp b k))).or
    ((Primrec.nat_le.comp b k).and (twins_pr m v i b (Primrec.nat_sub.comp k b)))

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
