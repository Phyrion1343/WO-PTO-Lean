import OneYTruth.WeakTR.PortOrdinaryRows

/-! Section 5.2 for ordinary copies. Use the old ticket, with no minimisation in the target diagram. -/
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

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay

variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

variable (st : Staff k₀ d p₀ f l₀ reds) (vis : ¬Dormant k₀ d p₀ f l₀ reds u)
include rs₀ hs₀ ts₀ rows bill st vis

variable (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
include mrk mrk' bk

theorem OrdinaryCopy.ticketRows :
    TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap := by
  refine ⟨pay.booked s hs₀ ts₀ bill,?_,pay.agrees s hs₀ ts₀ rows bill⟩
  intro v i m₀ w u hv hi pos tick peak
  obtain ⟨k,y,p,hy⟩ := (hs₀ _).mp hv
  have n := ((pay.map.eq _ _ _).mp p).1
  have q := (pay.places s p).mp pos
  have t := (ts₀ p).mp tick
  obtain ⟨r,path,_,_⟩ := (rows.2.1 _ hy).2.2.2 i hi q
  obtain ⟨_,a⟩ := pay.map.full n (pay.earlier p path.1)
  obtain rfl := (pay.peak s p a q path).unique s pay.tgt (pay.map.bound s p) peak
  obtain ⟨blue,red⟩ := bill.2.1 _ _ _ _ _ hy hi q t path
  refine ⟨fun h => blue (fun m => h ((rs₀ _).mpr ⟨_,_,a,m⟩)),?_⟩
  intro z' r' new
  have l := (rs₀.at_image s pay.map a).mp r'
  obtain ⟨_,nap,_⟩ := st _ l
  exact pay.pays s vis mrk mrk' bk p a l nap new (red _ l nap)
    (member_ord bk.cap (bill.1.entry hy hi q t).1)

#print axioms OrdinaryCopy.ticketRows

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
