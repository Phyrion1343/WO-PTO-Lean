import OneYTruth.WeakTR.PortRightRoot

/-! The two possible payments from a positive last position, on the actual numerical history. -/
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

def Payment (m : ℕ) (ι : N) (k r y : Obj A) :=
  ∃ a b v, num A a = k ∧ num A b = r ∧ num A v = y ∧ Script.Internal.Pays A m ι a b v

section
omit s [Nonempty R] [Nonempty O]

omit [Nonempty N] in
theorem succ_eq {a b : N} (p : Register.Later (num A a) (num A b)) :
    b = A.raw.S a := by
  have q : Register.Later (num A a) (num A (A.raw.S a)) :=
    ⟨(SetTree.successor _ _ _).mpr (.inr rfl),fun _ => (SetTree.successor _ _ _).mp⟩
  exact SetTree.injective A (later_same p q (numeral_ord _ _) (numeral_ord _ _))

theorem payments (tip : Register.Later x (width ht₀ A M ι₀)) (e : Leg M ι₀ r x y)
    (sz : Register.Later r h) (st : Stats ht₀ A M ι₀ x h v) :
    (v = tag₁ A ∧ Payment M ι₀ (zero A) r y) ∨
    (v = slot A 2 ∧ Payment M ι₀ (tag₁ A) (zero A) y) := by
  obtain ⟨_,_,_,rfl,rfl,rfl,e⟩ := e
  obtain ⟨_,t,rfl,rfl⟩ := st
  obtain rfl := SetTree.injective A t
  rcases final_root ht₀ A M _ _ _ _ (succ_eq tip) (succ_eq sz) e with ⟨l,p⟩|⟨l,p⟩
  · exact .inl ⟨congrArg (num A) l,_,_,_,rfl,rfl,rfl,p⟩
  exact .inr ⟨congrArg (num A) l,_,_,_,rfl,rfl,rfl,p⟩

theorem ordinary_root (tip : Register.Later x (width ht₀ A M ι₀)) (e : Leg M ι₀ r x y)
    (sz : Register.Later r h) (st : Stats ht₀ A M ι₀ x h (tag₁ A)) :
    Payment M ι₀ (zero A) r y :=
  ((payments ht₀ tip e sz st).resolve_right fun u => tag₁₂ A u.1).2

theorem carrier_root (tip : Register.Later x (width ht₀ A M ι₀)) (e : Leg M ι₀ r x y)
    (sz : Register.Later r h) (st : Stats ht₀ A M ι₀ x h (slot A 2)) :
    Payment M ι₀ (tag₁ A) (zero A) y :=
  ((payments ht₀ tip e sz st).resolve_left fun u => tag₁₂ A u.1.symm).2
end
#print axioms payments

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
