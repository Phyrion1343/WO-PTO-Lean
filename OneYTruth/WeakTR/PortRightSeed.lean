import OneYTruth.WeakTR.PortRightLow
import OneYTruth.WeakTR.ReadParents
import OneYTruth.WeakTR.HistoryPath
import OneYTruth.WeakTR.Packets

/-! The diagram seen at q in section 7.1 has no initial gates. -/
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

def UnitPacket (A : Numbers B) (k : ℕ) (p f l : Obj A) :=
  ∃ w g t, StandardHead (tag₁ A) w ∧ Formed (k+1) (tag₁ A) (slot A 2) w g t p f l

theorem unit_packet (A : Numbers B) (k : ℕ) : ∃ p f l, UnitPacket A k p f l := by
  obtain ⟨w,h⟩ := standard s (numeral_ord A (A.raw.S A.raw.zero)) (z_one A)
  obtain ⟨g,u⟩ := uniform (numeral_ord A (digit A 2)) (.inl ((slot_lt A 0 2).mpr (by decide)))
    (Addr (zero A))
  obtain ⟨t,v⟩ := uniform (numeral_ord A (digit A 1)) (.inl (z_one A)) (Addr (zero A))
  obtain ⟨p,z⟩ := codes 1 (parent A) (length (k+1))
  obtain ⟨f,q⟩ := codes 0 (letter w g t) (length (k+1))
  obtain ⟨l,e⟩ := codes 0 (data A) (length (k+1))
  exact ⟨p,f,l,w,g,t,h,z_one A,numeral_ord A (digit A 2),
    ⟨(slot_lt A 1 2).mpr (by decide),fun i n => (SetTree.successor A _ i).mp n⟩,
    h.locked.1,h.stop,u,v,z,q,e⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem UnitPacket.start (p : UnitPacket A k₀ p₀ f l₀) :
    RightStart k₀ (Diagram (slot A (length (k₀+1))) p₀ f l₀) := by
  obtain ⟨_,_,_,u,v⟩ := p
  exact ⟨_,u,_,_,_,_,_,_,rfl,v⟩

#print axioms unit_packet

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
