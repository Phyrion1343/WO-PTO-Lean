import OneYTruth.WeakTR.PortDivisionFees

/-! A copied column is visible precisely when its source was visible. Copied links still read the same positions. -/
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


variable (div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂)
include div₀

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)

variable (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : Division e p₁ f' l₁ x' m c b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x)
    (lab : ∀ i j r, Twin D g' g i j → MarkAt l₂ j r → MarkAt l₃ i r)
include sh dv cut

include rs₀ lab in
theorem Division.audience :
    Audience k₀ (Twin D g' g) reds' e' p₃ l₃ d' p₂ W₀ l₂ := by
  have win := dv.audience.spine.whole cut
  refine ⟨Twin.sibling_spine s sh.map div₀.map win sh.src div₀.src dv.audience.spine sh.ed div₀.ed,
    ?_,fun t p => lab _ _ _ t p⟩
  intro v
  constructor
  · rintro ⟨_,_,_,_,_,p,q⟩
    exact ⟨(div₀.map.pos.onto _).mpr ⟨_,p⟩,fun r => dv.audience.not_asleep q
      ((div₀.asleep s rs₀ dv.staff (div₀.map.origin s p)).mp r)⟩
  rintro ⟨n,q⟩
  obtain ⟨_,y,k,l,p⟩ := div₀.map.all s n
  obtain ⟨_,a⟩ := (dv.audience.showAt _).mpr ⟨l,fun t => q ((div₀.asleep s rs₀ dv.staff p).mpr t)⟩
  obtain ⟨_,r⟩ := sh.map.full k (dv.audience.spine.ends a).1
  exact ⟨_,Twin.copy s sh.map div₀.map win a r p⟩

include hs₀ ts₀ in
theorem Division.links :
    RowLinks (Twin D g' g) b homes' tickets' W₀ l₂ W₁ := by
  rintro u y j v ⟨k,i,l,a,b,t⟩ q
  have sp := dv.audience.spine
  have win := sp.whole cut
  have n := (sh.map.coordinates a).1
  have rp := div₀.rep s n
  have vp := sh.rep s n
  have left := sh.map.origin s a
  have right := div₀.map.origin s b
  have ord := (rp.ordinary div₀.src div₀.tgt right).mp q
  rw [vp.mirror left]
  constructor
  · rintro ⟨_,edge,h⟩
    obtain ⟨_,x,edge',pos,r⟩ := (dv.links t ord).mp edge
    obtain ⟨_,m⟩ := div₀.map.full n (sp.ends r).2
    exact ⟨_,_,(rp.mirror right).mpr ⟨_,edge',m⟩,(div₀.position s hs₀ ts₀ right).mpr pos,
      Twin.copy s sh.map div₀.map win r h m⟩
  rintro ⟨_,_,l,p,r⟩
  obtain ⟨_,e,m⟩ := (rp.mirror right).mp l
  obtain ⟨_,h⟩ := dv.audience.ordinary dv.raw
    (dv.raw.inside _ _ _ (sp.ends t).2 e) (dv.raw.targets.target e)
  exact ⟨_,(dv.links t ord).mpr ⟨_,_,e,(div₀.position s hs₀ ts₀ right).mp p,h⟩,
    Twin.reverse s sh.map div₀.map win h m r (sp.ends h).1⟩

#print axioms Division.audience
#print axioms Division.links

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
