import OneYTruth.WeakTR.PortSingleTrim

/-! Each bare step with a bounded tail mark has a genuine locked payment on the solid diagram. -/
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

variable (dv : Display op cost 0 D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

variable (first : AllRed d l₀ reds) (mrk : MarkedBy d l₀ top)
    (at₀ : D v u) (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A)
include first mrk


theorem Display.single_paid (step : SingleTurn d p₀ f l₀ z) (fr : Framed z) (mz : BoundedMarks top z) :
    PaidSingle op cost K 0 b bound Θ₀ cap (Diagram e p₁ f' l₁) z := by
  rcases step with sp|⟨u,tip,ne,step⟩
  · exact dv.single_split s rs pos first mrk sp mz
  have awake : ¬Dormant 0 d p₀ f l₀ reds u := by
    rintro ⟨x,z,_,q,n,l⟩
    obtain rfl := q.1.2.1
    exact SetTree.irrefl _ (l.down (member_ord dv.raw.tree.ord q.1.1) n)
  obtain ⟨v,at₀⟩ := (dv.audience.showAt _).mpr ⟨tip.1.1,awake⟩
  rcases step with er|mv|⟨x,r,fire,c,nc,a',g,d',h,p₂,W₀,l₂,rfl,pack,ed,wd,lab⟩|⟨norm,hit,m,o,q⟩
  · exact dv.single_erase s rs pos first mrk at₀ tip ne er mz
  · exact dv.single_copy s rs pos first mrk at₀ tip ne mv mz
  · have hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂ :=
      ⟨dv.raw,fire,(packed_iff s).mp pack,ed,wd,lab,(Framed.unpack.mp fr).tables⟩
    have inside := hot.old hot.map.first
    obtain ⟨x',cut⟩ := dv.audience.ordinary dv.raw inside fire.root.1
    exact hot.single_heat s rs dv pos first mrk at₀ cut ne nc (Framed.unpack.mp fr)
      (BoundedMarks.unpack.mp mz) (first.2 _ inside fire.root.1)
  exact dv.single_delta s rs pos first mrk at₀ tip ne norm hit o q mz

#print axioms Display.single_paid

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
