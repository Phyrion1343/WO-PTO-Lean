import OneYTruth.WeakTR.PortRightPanelBounds

/-! Reserve zero for an empty string. Charge nonempty strings at one plus their normalized work rank. -/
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

def Receipt (M : ℕ) (ι : N) (K : Class₂ A) (x a e m : Obj A) :=
  ∃ i b v w, num A v = x ∧ num A (Script.Internal.plus ht₀ A (digit A 3) b) = a ∧
    num A (Script.Internal.plus ht₀ A ((widthNo ht₀ M).app i) b) = e ∧
    HasBasin A M ι v (Script.Internal.plus ht₀ A (digit A 3) b)
      (Script.Internal.plus ht₀ A ((widthNo ht₀ M).app i) b) ∧
    FitsPanel A M i ι (digit A 3) b ∧ mem a e ∧ K (num A i) w ∧ Plus (tag₁ A) w m

def StringAt (M : ℕ) (ι : N) (K : Class₂ A) (x a e m : Obj A) :=
  (m = zero A ∧ a = e) ∨ Receipt ht₀ M ι K x a e m

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rec₀ : Receipt ht₀ M ι₀ K x a e m)
include rec₀

section
omit s [Nonempty R] [Nonempty O]

theorem Receipt.bounds :
    mem x a ∧ mem a e ∧ Le e (width ht₀ A M ι₀) := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,h,_,p,_⟩ := rec₀
  obtain ⟨l,_,u⟩ := basin_bounds ht₀ A _ _ _ _ _ h
  exact ⟨(SetTree.lt_num _ _ _).mpr l,p,(le_num _ _ _).mpr u⟩

theorem Receipt.cost : IsOrd m ∧ mem (zero A) m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩ := rec₀
  exact ⟨p.ord,p.le.down p.ord (z_one A)⟩

end
omit rec₀ in
theorem price_receipt (book : Ledger ht₀ M t K) (p : K (num A ι₀) w) :
    ∃ m, Plus (tag₁ A) w m :=
  Forest.plus s (numeral_ord A (digit A 1)) (member_ord book.ord (book.valid _ _ p).2.2)

omit rec₀ in
theorem follow_price (book : Ledger ht₀ M t K) (p : K (num A ι₀) w)
    (q : Plus (tag₁ A) w m) (st : WorkStep ht₀ A M ι₀ ι₁) :
    ∃ w' m', K (num A ι₁) w' ∧ Plus (tag₁ A) w' m' ∧ mem m' m := by
  obtain ⟨_,k,d⟩ := follow_work s book p st
  obtain ⟨_,l⟩ := price_receipt s book k
  exact ⟨_,_,k,l,sum_lt s (member_ord book.ord (book.valid _ _ p).2.2) l q d⟩

#print axioms follow_price

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
