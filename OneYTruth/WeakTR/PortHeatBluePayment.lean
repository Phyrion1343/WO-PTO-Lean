import OneYTruth.WeakTR.PortHeatBluePlan

/-! A blue heat gives an actual locked move at the reserved arity. -/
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

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs
variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b) (first : mem (zero A) reds)
    (mrk : MarkedBy d l₀ top) (at₀ : D v u) (cut : D x' x)
    (ne : u ≠ zero A) (nc : mem (zero A) c)
    (raw : Frame d' p₂ W₀ l₂) (mz : MarkedBy d' l₂ top)
include dv pos first mrk at₀ cut ne nc raw mz

theorem Burn.blue_payment (nr : ¬mem x reds) :
    Follows op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) (Diagram d' p₂ W₀ l₂) := by
  have vis := dv.visible s rs pos
  obtain ⟨r',i,z,pivot⟩ := dv.pivot_exists s hot.fire rs.coords
  have fire' := dv.fire_visible s hot.fire cut at₀ nr pivot rs.coords rs.tickets vis
  obtain ⟨e',g',h',b',p₃,W₁,l₃,sh⟩ := visible_burn s vis fire' hot.map.copies
  obtain ⟨F,idx,plan⟩ := dv.blue_plan s rs nr pivot
  obtain ⟨_,reds₀⟩ := replicate_set s hot.map reds
  obtain ⟨_,homes₀⟩ := replicate_set s hot.map homes
  obtain ⟨_,tab⟩ := hot.ledger s idx reds r' (zero A) tickets Θ₀ cap
  have k := hot.blue_display s tab homes₀ reds₀ raw sh dv cut at₀ nr pivot plan rs
    pos (rs.lift_marks s mrk) (rs.lift_marks s mz)
  have z₀ := (at_zero hot.map.ord).resolve_left (Ne.symm ne)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,(reds₀ _).mpr ⟨_,_,hot.map.original s z₀,first⟩,k,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr (k.visible s rs pos),vis,.inr ⟨_,fire'.1,
      fun h => ne ((dv.audience.is_zero vis dv.raw at₀).mp h.2),
      .inl (.inr (.inr (.inl ⟨_,_,fire',_,nc,_,_,_,_,_,_,_,rfl,
        (packed_iff s).mpr sh.map,sh.ed,sh.wd,sh.lab⟩)))⟩⟩⟩

#print axioms Burn.blue_payment

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
