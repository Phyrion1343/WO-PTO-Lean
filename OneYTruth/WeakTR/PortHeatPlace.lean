import OneYTruth.WeakTR.PortHeatIntervals

/-! Every position in a heated word is either an old row at its shifted coordinate or an additional occurrence of the pivot. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


def Slide (c k i j : Obj A) := ShiftRow c k i j ∨ (i = c ∧ Insert c k j)

variable (oc : IsOrd c) (ok : IsOrd k) (pos : mem (zero A) c)
include ok

theorem shift_le (p : ShiftRow c k i v) (q : ShiftRow c k j w) :
    Le v w ↔ Le i j := by
  constructor
  · rintro (l|rfl)
    · exact .inl ((p.lt s ok q).mp l)
    exact .inr (p.inj s ok q)
  rintro (l|rfl)
  · exact .inl ((p.lt s ok q).mpr l)
  exact .inr (ShiftRow.single s ok p q)

theorem Slide.lower (p : Slide c k i v) (q : ShiftRow c k j w) : mem w v ↔ mem j i := by
  rcases p with p|⟨rfl,p⟩
  · exact q.lt s ok p
  exact shifted_lt s ok q p

theorem Slide.upper (p : Slide c k i v) (q : ShiftRow c k j w) : Le v w ↔ Le i j := by
  rcases p with p|⟨rfl,p⟩
  · exact shift_le s ok p q
  refine ⟨?_,fun l => .inl ((inserted_lt s ok q p).mpr l)⟩
  rintro (l|rfl)
  · exact (inserted_lt s ok q p).mp l
  obtain ⟨_,l,t⟩ := p
  exact (q.off s (t.le.ord t.ord) ok ⟨_,l,t⟩).elim

theorem Slide.origin (p : Slide c k i v) (q : Slide c k j v) : i = j := by
  rcases p with p|⟨rfl,p⟩ <;> rcases q with q|⟨rfl,q⟩
  · exact p.inj s ok q
  · obtain ⟨_,l,t⟩ := q
    exact (p.off s (t.le.ord t.ord) ok ⟨_,l,t⟩).elim
  · obtain ⟨_,l,t⟩ := p
    exact (q.off s (t.le.ord t.ord) ok ⟨_,l,t⟩).elim
  rfl

include oc pos in
theorem Slide.total (o : IsOrd v) : ∃ i, Slide c k i v := by
  rcases heat_cover s oc ok pos o with h|⟨_,h⟩
  · exact ⟨_,.inr ⟨rfl,h⟩⟩
  exact ⟨_,.inl h⟩

theorem Slide.place (p : Slide c k i v) (ht : Heating c d u g t a b w) (plus : Plus c k u)
    (l : InPort i d) : Place (Raise c g t) d i v := by
  refine ⟨l,?_⟩
  intro j w z q
  have r := raise_shift s ht plus q
  exact ⟨(p.lower s ok r).symm,(p.upper s ok r).symm⟩

include pos in
theorem Slide.in_port (p : Slide c k i v) (r : ShiftRow c k j w) :
    InPort v w ↔ InPort i j := by
  have z : ShiftRow c k (zero A) (zero A) := .inl ⟨pos,rfl⟩
  exact and_congr (p.lower s ok z) (p.upper s ok r)

#print axioms Slide.in_port

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
