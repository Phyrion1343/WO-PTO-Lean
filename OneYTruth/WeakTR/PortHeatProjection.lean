import OneYTruth.WeakTR.PortHeatCoords

/-! Equation (15) in position form. The interval of each raised or inserted row stays inside its original interval. -/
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
variable (book : Booked op b W₀ homes' tickets' Θ₀ cap)
include hs₀ tgt bank₀ next₀ book
variable (red : mem x reds)
include red

omit hs₀ tgt next₀ book in
theorem Burn.red_shift (p : Image h k y v) (ord : Ordinary l₀ y) (ne : y ≠ x)
    (sz : SizeAt f y i) (sz' : SizeAt W₀ v j) :
    Retain f l₀ r x y k i j ∧ (mem y homes → ∀ t,
      Coord b tickets' v j t ↔ Coord b tickets y i t) := by
  have rt : Retain f l₀ r x y k i j := by
    by_cases cy : Cone f l₀ r x y
    · exact .inl ⟨cy,hot.heated s p (.inl ⟨cy,ne⟩) sz sz'⟩
    exact .inr ⟨cy,sz.unique hot.src.words
      ((hot.cold_size s p (off_cone hot.src ord cy) ne).mp sz')⟩
  obtain ⟨_,a,pos⟩ := (hot.src.points _ (hot.member p)).positive
  obtain rfl := a.unique hot.src.words sz
  have place := (hot.keep_place s p ord rt).mpr (SizeAt.place sz ⟨pos,.inr rfl⟩)
  exact ⟨rt,fun m _ => hot.coord_same s tab rows bill bank₀ p m rt place (.inr (.inr red))⟩

theorem Burn.red_project (posB : mem (zero A) b) (p : Image h k y v) (ord : Ordinary l₀ y) (ne : y ≠ x)
    (rt : RouteAt f l₀ r x y k i j) (pl : HasPlace W₀ j v)
    (pos : Position b homes' tickets' v j t) : Position b homes tickets y i t := by
  rcases rt with ⟨cy,q⟩|⟨n,rfl⟩
  case inr => exact (hot.plain_position s tab rows bill hs₀ bank₀ p pl (.inl n)).mp pos
  have old := (hot.raise_place s p (.inl ⟨cy,ne⟩) q).mp pl
  have oi := old.ord hot.src.words
  rcases SetTree.Build.compare _ _ oi hot.ord with l|l
  · have e := q.below hot.ord l
    subst j
    exact (hot.plain_position s tab rows bill hs₀ bank₀ p pl (.inr l)).mp pos
  have hy := (rows.at_heat s hot.src (hot.member p) cy hot.fire.2.2.1).mpr (rows.1 _ red)
  have hv := (hs₀.at_image s hot.map p).mpr hy
  have hv₀ := (Position.local_iff hv).mp pos
  have bi := Le.down (l.symm.imp id Eq.symm) oi (hot.pivot_high s rows p hy cy)
  obtain ⟨_,_,tick,_,_,⟨i₀,v₀,d,w,_⟩,_⟩ := bill.1 _ _ hy bi old
  have ok := hot.count p
  obtain ⟨i₁,u⟩ := ShiftRow.total s hot.ord ok hot.positive oi
  obtain ⟨j₀,s₀⟩ := ShiftRow.total s hot.ord ok hot.positive (member_ord oi d.1)
  have rt₀ : Retain f l₀ r x y k i₀ j₀ := .inl ⟨cy,s₀⟩
  have rt₁ : Retain f l₀ r x y k i i₁ := .inl ⟨cy,u⟩
  have lt := (q.lower s ok s₀).mpr d.1
  have pos₀ := Le.down (d.2 _ bi) (member_ord oi d.1) posB
  have pl₀ := (hot.keep_place s p ord rt₀).mpr (old.earlier hot.src.words (.inl d.1) pos₀)
  have pl₁ := (hot.keep_place s p ord rt₁).mpr old
  have low := (hot.coord_same s tab rows bill bank₀ p hy rt₀ pl₀ (.inr (.inr red))).mpr w
  have top := (hot.coord_same s tab rows bill bank₀ p hy rt₁ pl₁ (.inr (.inr red))).mpr
    (.inr ⟨bi,_,tick⟩)
  refine .inl ⟨hy,.inr ⟨bi,_,_,_,d,w,.inr ⟨bi,_,tick⟩,
    hv₀.lower s tgt book bank₀ next₀ hv pl low lt,?_⟩⟩
  rcases (q.upper s ok u).mpr (.inr rfl) with l|e
  · exact .inl ((book.at_end bank₀ next₀ hv pl₁ top).strict s tgt book bank₀ next₀ hv pl₁ hv₀ l)
  subst i₁
  exact hv₀.upper book bank₀ hv pl top

#print axioms Burn.red_project

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
