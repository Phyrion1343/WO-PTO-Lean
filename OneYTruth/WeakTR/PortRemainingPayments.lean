import OneYTruth.WeakTR.PortDivisionPay

/-! Reduction of §6.2 to the two positive copy operations. Only these need to change a seam. -/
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

def MovesPaid (op cost K : Class₂ A) (k : ℕ) (b top bound Θ₀ cap : Obj A)
    (move : Obj A → Obj A → Obj A → Obj A → Obj A → Obj A → Prop) :=
  ∀ ⦃D : Class₂ A⦄ ⦃d p f l homes reds tickets e q h t v u z⦄,
    Display op cost k D b bound Θ₀ cap d p f l homes reds tickets e q h t →
    mem (zero A) reds → MarkedBy d l top → D v u → Bare d p l u → u ≠ zero A →
    move d p f l u z → Framed z → BoundedMarks top z →
    Follows op cost K k b bound Θ₀ cap (Diagram e q h t) z

def PositivePay (_d p f l u z : Obj A) := RealMove (tag₁ A) p f l u z

def ThermalPay (d p f l u z : Obj A) := ∃ x c, HeatStep d p f l u x c z
variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

theorem Reserve.payments (pos : mem (zero A) b)
    (ordinary : MovesPaid op cost K k₀ b top bound Θ₀ cap PositivePay)
    (heat : MovesPaid op cost K k₀ b top bound Θ₀ cap ThermalPay) :
    Payments J K op cost k₀ b scene bound Θ₀ cap := by
  intro D d p f l homes reds tickets e q h t z y dv first sv here₀ iz _ fr step
  have mk := scene_marked rs.frozen here₀ sv.2.1
  have mv : LockedPlay J b (Diagram d p f l) z := by
    apply WithAnswer.forget (y:=y)
    refine ⟨fr,_,_,_,_,rfl,dv.raw,?_⟩
    rcases step with r|⟨_,a,n,_,t⟩
    · exact .inl r
    exact .inr ⟨_,a,n,t⟩
  have mz : BoundedMarks top z := by
    have k := (sv.step s mv).2.1
    obtain ⟨_,_,_,_,rfl,_⟩ := fr
    exact BoundedMarks.unpack.mpr (scene_marked rs.frozen iz k)
  rcases step with r|⟨u,tip,n,w,t⟩
  · exact dv.split_pay s rs pos first mk r mz
  obtain ⟨v,p⟩ := (dv.audience.showAt _).mpr ⟨tip.1.1,w⟩
  rcases t with (r|r|r|⟨k,_,o,r⟩)|r
  · exact dv.erase_pay s rs pos first mk p tip n r mz
  · exact ordinary dv first mk p tip n r fr mz
  · exact heat dv first mk p tip n r fr mz
  · exact dv.delta_pay s rs pos first mk p tip n k o r mz
  exact dv.act_pay s rs pos first p tip n r fr

#print axioms Reserve.payments

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
