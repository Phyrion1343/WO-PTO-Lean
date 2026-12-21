import OneYTruth.WeakTR.PortRightDiagram

/-! Uniqueness and height bounds for every parent in a genuine script node. -/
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

section
omit s [Nonempty R] [Nonempty O]

include ht₀ in
theorem parent_single (A : Numbers B) (m : ℕ) (ι r i j k : N)
    (p : Parent A m ι r i j) (q : Parent A m ι r i k) : j = k := by
  let a := variableAt B 0
  let b := variableAt B 1
  let c := variableAt B 2
  let d := variableAt B 3
  let e := variableAt B 4
  let t := (a.parent b c d A m).imp ((a.parent b c e A m).imp (d.eq e))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then r else if n = 2 then i else if n = 3 then j else k
  exact t.send ht₀ (fun _ l u => Option.some.inj (l.symm.trans u)) τ p q

include ht₀ in
theorem Leg.unique (p : Leg M ι₀ r i j) (q : Leg M ι₀ r i k) : j = k := by
  obtain ⟨_,_,_,rfl,rfl,rfl,p⟩ := p
  obtain ⟨_,_,_,v,w,rfl,q⟩ := q
  obtain rfl := SetTree.injective A v
  obtain rfl := SetTree.injective A w
  exact congrArg (num A) (parent_single ht₀ A _ _ _ _ _ _ p q)

theorem Leg.bounds (p : Leg M ι₀ r i j) (v : mem i (width ht₀ A M ι₀))
    (st : Stats ht₀ A M ι₀ i a b) : mem j i ∧ mem r a := by
  obtain ⟨_,_,_,rfl,rfl,rfl,p⟩ := p
  obtain ⟨_,e,rfl,rfl⟩ := st
  obtain rfl := SetTree.injective A e
  obtain ⟨l,q,_⟩ := Script.Internal.bounds ht₀ A _ _ _ _ _ ((SetTree.lt_num _ _ _).mp v) p
  exact ⟨(SetTree.lt_num _ _ _).mpr l,(SetTree.lt_num _ _ _).mpr q⟩

omit [Nonempty N] in
theorem Leg.finite (p : Leg M ι₀ r i j) : mem r (omega A) := by
  obtain ⟨_,_,_,rfl,_⟩ := p
  exact full _ _
end

#print axioms Leg.bounds
#print axioms Leg.unique

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
