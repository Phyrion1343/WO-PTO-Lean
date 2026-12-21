import OneYTruth.WeakTR.PortHeatAlign

/-! Section 5.3. Ticket agreement for every high edge, without a new minimization. -/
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

include hs₀ in
theorem Burn.agrees : Agrees b W₀ homes' tickets' := by
  intro v w j' j m t hy e hi l pl ticket
  obtain ⟨k,y,p,a⟩ := (hs₀ _).mp hy
  have ord : Ordinary l₀ y := .inl (rows.2.1 _ a).2.1.1
  have pv := (link_place e).earlier hot.tab.words l (pl.pos hot.tab.words)
  rcases hot.origins s p ord e with ⟨i',z,rt,edge,q⟩|⟨rfl,_,gap,q⟩
  · rcases hot.classify s p (pl.ord hot.tab.words) with ⟨cy,ins⟩|⟨_,u⟩
    · exact (hot.fresh s tab q pl (hot.cross_insert s p ord rt edge cy ins l) ins).mpr
        ((hot.fresh s tab p pv cy ins).mp ticket)
    obtain ⟨n,d,_,tick,adj⟩ := (hot.retained s tab p pv u).mp ticket
    obtain ⟨le,keep,adj'⟩ := hot.cross (reds:=reds) (r':=r') s p ord rt edge u l
    exact (hot.retained s tab q pl keep).mpr ⟨n,d,_,bill.2.2 _ _ _ _ _ _ a edge
      ((hot.above s rows p a u.route).mp hi) le
      ((hot.keep_place s q (hot.src.targets.target edge) keep).mp pl) tick,adj' adj⟩
  exact hot.overlap s tab p q gap pv pl ticket

theorem Burn.unique (p : Image h k y v) (hy : mem y homes) (hi : mem b j)
    (pl : HasPlace W₀ j v) (tick : Tick tickets' v j m w)
    (other : Tick tickets' v j m' w') : m' = m ∧ w' = w := by
  rcases hot.classify s p (pl.ord hot.tab.words) with ⟨cy,ins⟩|⟨_,u⟩
  · obtain ⟨_,_,e,a⟩ := (hot.fresh s tab p pl cy ins).mp tick
    obtain ⟨_,_,e',a'⟩ := (hot.fresh s tab p pl cy ins).mp other
    exact ⟨e'.trans e.symm,a'.single s (hot.count p) a⟩
  obtain ⟨_,_,_,t,q⟩ := (hot.retained s tab p pl u).mp tick
  obtain ⟨_,_,_,t',q'⟩ := (hot.retained s tab p pl u).mp other
  have old := (hot.keep_place s p (.inl (rows.2.1 _ hy).2.1.1) u).mp pl
  obtain ⟨rfl,rfl⟩ := (bill.1.entry hy ((hot.above s rows p hy u.route).mp hi)
    old t).2.2.2 _ _ t'
  exact ⟨rfl,q'.single s (hot.count p) (old.ord hot.src.words) q⟩

#print axioms Burn.agrees
#print axioms Burn.unique

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
