import OneYTruth.WeakTR.PortHeatAgreement

/-! Coverage of inherited obligations and the charge to the earlier root for each new high row. -/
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

variable (tab : Reticket F f l₀ r x h reds r' m₀ tickets W₀ tickets' Θ₀ cap)
include tab
variable (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂)
include rows bill

include hs₀ rs₀ tgt in
theorem Burn.covers (st : Staff k₀ d p₀ f l₀ reds) (vis : ¬Dormant k₀ d p₀ f l₀ reds u)
    (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
    (blue : ¬mem x reds → m₀ = zero A) (red : mem x reds → RedPrice cost p₀ l₀ u m₀) :
    Covers cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' := by
  intro v j m w t hv hi pl tick peak
  obtain ⟨k,y,p,hy⟩ := (hs₀ _).mp hv
  have n := ((hot.map.eq _ _ _).mp p).1
  have cp := hot.block tgt
  rcases hot.classify s p (pl.ord hot.tab.words) with ⟨cy,ins⟩|⟨_,q⟩
  · obtain ⟨_,_,rfl,_⟩ := (hot.fresh s tab p pl cy ins).mp tick
    obtain ⟨_,lt,a⟩ := ins
    obtain ⟨_,t'⟩ := hot.map.full (.inl (n.down hot.map.count lt)) hot.map.first
    obtain rfl := (hot.inserted_peak s p cy lt a t').unique s tgt (hot.map.bound s p) peak
    rw [rs₀.at_image s hot.map t']
    refine ⟨blue,?_⟩
    intro z r _
    exact cp.inserted s mrk mrk' bk hot.fire.2.1 (red r)
      (hot.map.block p (cy.range s hot.src (hot.member p))) t' lt
  have place := (hot.keep_place s p (.inl (rows.2.1 _ hy).2.1.1) q).mp pl
  have bi := (hot.above s rows p hy q.route).mp hi
  obtain ⟨m',_,_,old,_⟩ := (hot.retained s tab p pl q).mp tick
  obtain ⟨z,path,_,_⟩ := (rows.2.1 _ hy).2.2.2 _ bi place
  obtain ⟨_,a⟩ := hot.map.full n (hot.earlier p path.1)
  obtain rfl := (hot.peak s p (.inl (rows.2.1 _ hy).2.1.1) path q a).unique s tgt
    (hot.map.bound s p) peak
  obtain ⟨h,r⟩ := bill.2.1 _ _ _ _ _ hy bi place old path
  rw [rs₀.at_image s hot.map a]
  refine ⟨h,?_⟩
  intro z' rz new
  obtain ⟨_,nap,_⟩ := st _ rz
  exact cp.pays s vis mrk mrk' bk p a rz nap new (r _ rz nap) (member_ord bk.cap m')

#print axioms Burn.covers

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
