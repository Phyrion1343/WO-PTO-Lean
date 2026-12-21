import OneYTruth.WeakTR.PortHeatBluePayment

/-! Payment for both forms of heat. This completes the induction of sections 4–6. -/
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

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

theorem Reserve.thermal_payment (pos : mem (zero A) b) :
    MovesPaid op cost K k₀ b top bound Θ₀ cap ThermalPay := by
  intro D d p₀ f l₀ homes reds tickets e p₁ f' l₁ v u z dv first mrk at₀ tip ne mv fr mz
  obtain ⟨x,r,fire,c,nc,a',g,d',h,p₂,W₀,l₂,rfl,pack,ed,wd,lab⟩ := mv
  have raw := Framed.unpack.mp fr
  have marks := BoundedMarks.unpack.mp mz
  have map := (packed_iff s).mp pack
  have hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂ :=
    ⟨dv.raw,fire,map,ed,wd,lab,raw.tables⟩
  obtain ⟨x',cut⟩ := dv.audience.ordinary dv.raw (hot.old map.first) fire.root.1
  by_cases red : mem x reds
  · exact hot.red_payment s rs dv pos first mrk at₀ cut ne nc raw marks red
  exact hot.blue_payment s rs dv pos first mrk at₀ cut ne nc raw marks red

omit rs in
theorem all_paid (k : ℕ) : Pays s A k := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs pos
  exact rs.payments s pos (rs.ordinary_payment s pos) (rs.thermal_payment s pos)

omit rs in
theorem sleeping_packets (n : ℕ) :
    LockedAssertion s A n ∧ OpenAssertion s A n :=
  packet_induction s (all_paid s) n

#print axioms sleeping_packets

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
