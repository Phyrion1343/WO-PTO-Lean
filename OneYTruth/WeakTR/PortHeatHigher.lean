import OneYTruth.WeakTR.PortHeatUnitRise

/-! Above the former pivot, a red price retains the old coordinate. In a blue cone the two shifted coordinates are still consecutive. -/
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
variable (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
variable (data₀ : ScaleData F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀ a z)
include data₀

include bank₀ next₀

omit tab data₀ in
theorem Burn.free_above (hy : mem y homes) (ny : mem y d) (cy : Cone f l₀ r x y)
    (bl : Blue homes reds x) (lt : mem r i) (pl : HasPlace f i y)
    (t : Tick tickets y i m w) :
    m = zero A ∧ ∃ w', Coord b tickets y r w' ∧ mem w' w := by
  obtain ⟨_,e,b⟩ := (rows.blue_cone s hot.src bl hot.fire.2.2.1 ny cy).2 _ (.inl lt) pl
  have hi := (pl.ord hot.src.words).1 _ lt _ ((rows.2.1 _ bl.1).2.1.tall hot.src.words hot.fire.2.2.1)
  obtain ⟨_,z⟩ := bill.1.coord hy (pl.earlier hot.src.words (.inl lt) hot.positive)
    bank₀.base hot.ord
  exact ⟨(bill.2.1 _ _ _ _ _ hy hi pl t e).1 b.2,_,z,
    bill.1.strict s hot.src bank₀ next₀ hy pl z (.inr ⟨hi,_,t⟩) lt⟩

theorem Burn.higher_bill (p : Image h k y v) (hy : mem y homes)
    (cy : Cone f l₀ r x y) (lt : mem r i) (q : ShiftRow r k i j)
    (pl : HasPlace W₀ j v)
    (ih : ∀ j₀, mem j₀ j → mem b j₀ → HasPlace W₀ j₀ v → Billed op b tickets' v j₀) :
    Billed op b tickets' v j := by
  have rt : Retain f l₀ r x y k i j := .inl ⟨cy,q⟩
  have old := (hot.keep_place s p cy.1 rt).mp pl
  have oi := old.ord hot.src.words
  have br := hot.pivot_high s rows p hy cy
  have hi := oi.1 _ lt _ br
  obtain ⟨m,w,tick,n,mv,⟨i₀,u₀,l,t,o⟩,_⟩ := bill.1 _ _ hy hi old
  have oi₀ := member_ord oi l.1
  have ri := l.2 _ lt
  have hi₀ := Le.down ri oi₀ br
  obtain ⟨j₀,s₀⟩ := ShiftRow.total s hot.ord (hot.count p) hot.positive oi₀
  have ne := ShiftRow.next s (hot.count p) s₀ q l lt hot.ord
  have rt₀ : Retain f l₀ r x y k i₀ j₀ := .inl ⟨cy,s₀⟩
  have hj := (hot.above s rows p hy rt₀.route).mpr hi₀
  have pl₀ := pl.earlier hot.tab.words (.inl ne.1)
    (Le.up (at_zero bank₀.base).symm (s₀.ord oi₀) hj)
  obtain ⟨_,u₁,t',_⟩ := ih _ ne.1 hj pl₀
  have co : Coord b tickets' v j₀ u₁ := .inr ⟨hj,_,t'⟩
  obtain ⟨_,mu,_,t₁,g⟩ := (hot.retained s tab p pl₀ rt₀).mp t'
  have e := bill.1.single hy ((hot.keep_place s p cy.1 rt₀).mp pl₀)
    bank₀.base t (.inr ⟨hi₀,_,t₁⟩)
  subst u₀
  by_cases red : mem x reds
  · obtain rfl := (g.resolve_left (fun h => h.2.2.1 red)).2
    exact ⟨_,_,(hot.retained s tab p pl rt).mpr ⟨n,mv,_,tick,.inr ⟨.inr (.inr red),rfl⟩⟩,
      _,_,ne,co,o⟩
  have bl : Blue homes reds x := ⟨data₀.home,red⟩
  obtain ⟨rfl,w',atR,lo⟩ := hot.free_above s rows bill bank₀ next₀ hy (hot.member p)
    cy bl lt old tick
  have inter : Interior f l₀ r x y := ⟨cy,by
    rintro rfl
    exact opposite oi (.inl lt) ((height_place hot.fire.2.2.1 hot.src.words).mp old).2⟩
  have oldR := bill.blue_base s hot.src rows bank₀ next₀ bl hot.fire.2.2.1
    (hot.member p) inter data₀.size data₀.pos data₀.last atR
  obtain ⟨_,baseR,ordR⟩ := data₀.blue red
  have ow := member_ord bank₀.cap mv
  obtain rfl := later_same oldR baseR (member_ord ow lo) ordR
  have price := bank₀.ord.1 _ next₀.1 _ n
  have step := (bank₀.rule _ price _ _).mp o
  have gap := step.unit (member_ord step.1 step.2.1)
  have adj := (g.resolve_right (by
    rintro ⟨h|h|h,_⟩
    · exact h cy
    · exact opposite oi₀ ri h
    exact red h)).2.2.2
  have pos := Le.up (at_zero (member_ord ordR oldR.1)).symm ordR oldR.1
  obtain ⟨_,s₁⟩ := ShiftRow.total s ordR (hot.count p) pos ow
  obtain ⟨m',o'⟩ := free_step bank₀ price mu
    (ShiftRow.next s (hot.count p) adj s₁ gap lo ordR) (s₁.ord ow)
  exact ⟨_,_,(hot.retained s tab p pl rt).mpr
    ⟨n,m',_,tick,.inl ⟨cy,.inl lt,red,s₁⟩⟩,_,_,ne,co,o'⟩

#print axioms Burn.higher_bill

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
