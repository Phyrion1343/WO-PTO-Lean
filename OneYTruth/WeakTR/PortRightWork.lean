import OneYTruth.WeakTR.PortRightMoveLow

/-! Section 7.2. Keep the first 1342 fixed and forbid the creation of another literal one. -/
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

def WorkStep (A : Numbers B) (M : ℕ) (i j : N) :=
  B.test (stepIndex M) i j ∧ mem (slot A 4) (width ht₀ A M i) ∧
    ((countNo ht₀ M).app j = A.raw.zero ∨ B.test (withinIndex M) i (digit A 3))

def Work (A : Numbers B) (M : ℕ) (x y : Obj A) :=
  ∃ i j, num A i = x ∧ num A j = y ∧ WorkStep ht₀ A M i j

omit s [Nonempty R] [Nonempty O] in
theorem work_eq (A : Numbers B) (m : ℕ) (i j : N) :
    Work ht₀ A m (num A i) (num A j) ↔ WorkStep ht₀ A m i j := by
  constructor
  · rintro ⟨_,_,l,r,t⟩
    obtain rfl := SetTree.injective A l
    obtain rfl := SetTree.injective A r
    exact t
  exact fun t => ⟨_,_,rfl,rfl,t⟩

open Local.Diagram.Static.Rows
theorem work_low (A : Numbers B) (m : ℕ) : WRel (Work ht₀ A m) := by
  intro X Γ x y a b
  refine Defined.exN ?_
  intro Y Δ π m₀ i h
  refine Defined.exN ?_
  intro Z Θ ρ n₀ j k
  let l := (m₀.trans n₀).ground B
  have v := n₀.num h
  refine (Defined.arithmetic s ((Expr.num A v).eq (a.comp l))).and
    ((Defined.arithmetic s ((Expr.num A k).eq (b.comp l))).and
      ((Defined.test _ v k).and (Defined.and ?_
        (Defined.or ((countNo ht₀ m).defines k (Term.const _))
          (Defined.test _ v (Term.const _))))))
  have r := Known.apply (plain s v) (widthNo ht₀ m)
  refine r.use (P:=fun _ j => mem (slot A 4) (num A j)) ?_
  intro X1 C1 π1 v1 m1 h1
  exact Defined.arithmetic s ((Expr.const _ (slot A 4)).mem (Expr.num A h1))

#print axioms work_low

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
