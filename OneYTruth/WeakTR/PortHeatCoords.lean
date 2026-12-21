import OneYTruth.WeakTR.PortHeatBooked

/-! Transfer of compressed coordinates to the ticket table of the new diagram. -/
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

omit book bank₀ next₀ tgt hs₀
include bank₀
theorem Burn.adjust_coord (p : Image h k y v) (hy : mem y homes)
    (keep : Retain f l₀ r x y k i j) (pl : HasPlace W₀ j v)
    (co : Coord b tickets y i w) (cn : Coord b tickets' v j w') :
    Adjust f l₀ r x reds r' y k i w w' := by
  have old := (hot.keep_place s p (.inl (rows.2.1 _ hy).2.1.1) keep).mp pl
  rcases cn with ⟨h,rfl⟩|⟨h,_,t⟩
  · have a : Le i b := by
      rcases SetTree.Build.compare _ _ (old.ord hot.src.words) bank₀.base with t|t|t
      · exact .inl t
      · exact .inr t
      exact (opposite bank₀.base h ((hot.above s rows p hy keep.route).mpr t)).elim
    obtain rfl := co.low bank₀.base a
    by_cases cy : Cone f l₀ r x y
    · have lt := a.up hot.ord (hot.pivot_high s rows p hy cy)
      exact .inr ⟨.inr (.inl lt),(keep.route.low hot.ord lt).symm⟩
    exact .inr ⟨.inl cy,(keep.resolve_left (fun z => cy z.1)).2.symm⟩
  obtain ⟨_,_,_,tick,u⟩ := (hot.retained s tab p pl keep).mp t
  have hi := (hot.above s rows p hy keep.route).mp h
  obtain rfl := bill.1.single hy old bank₀.base co (.inr ⟨hi,_,tick⟩)
  exact u

theorem Burn.coord_same (p : Image h k y v) (hy : mem y homes)
    (keep : Retain f l₀ r x y k i j) (pl : HasPlace W₀ j v)
    (same : ¬Cone f l₀ r x y ∨ mem i r ∨ mem x reds) :
    Coord b tickets' v j w ↔ Coord b tickets y i w := by
  have old := (hot.keep_place s p (.inl (rows.2.1 _ hy).2.1.1) keep).mp pl
  constructor
  · intro c
    obtain ⟨_,a⟩ := bill.1.coord hy old bank₀.base (old.ord hot.src.words)
    have q := hot.adjust_coord s tab rows bill bank₀ p hy keep pl a c
    have e := q.single s (hot.count p) (old.ord hot.src.words) (.inr ⟨same,rfl⟩)
    exact e.symm ▸ a
  rintro (⟨l,e₀⟩|⟨h,_,q⟩)
  · subst w
    have eq : i = j := by
      rcases keep with ⟨cy,t⟩|⟨_,e⟩
      · exact Slide.below (.inl t) hot.ord (l.up hot.ord (hot.pivot_high s rows p hy cy))
      exact e
    subst j
    exact .inl ⟨l,rfl⟩
  obtain ⟨n,m,_⟩ := bill.1.entry hy h old q
  exact .inr ⟨(hot.above s rows p hy keep.route).mpr h,_,
    (hot.retained s tab p pl keep).mpr ⟨n,m,_,q,.inr ⟨same,rfl⟩⟩⟩

include hs₀
theorem Burn.plain_position (p : Image h k y v)
    (pl : HasPlace W₀ i v) (same : ¬Cone f l₀ r x y ∨ mem i r) :
    Position b homes' tickets' v i j ↔ Position b homes tickets y i j := by
  by_cases hy : mem y homes
  case neg =>
    rw [Position.away hy,Position.away (fun m => hy ((hs₀.at_image s hot.map p).mp m))]
  have hv := (hs₀.at_image s hot.map p).mpr hy
  have keep : Retain f l₀ r x y k i i := same.elim (fun h => .inr ⟨h,rfl⟩) Retain.low
  have a := fun w => hot.coord_same (w:=w) s tab rows bill bank₀ p hy keep pl
    (same.imp_right Or.inl)
  rw [Position.local_iff hy,Position.local_iff hv]
  unfold Fiber
  refine or_congr Iff.rfl ?_
  refine and_congr_right fun hi => exists_congr fun t => exists_congr fun z => exists_congr fun w =>
    and_congr_right fun lt => ?_
  have ot := member_ord (pl.ord hot.tab.words) lt.1
  rcases at_zero ot with rfl|n
  · have g : ∀ t y, Coord b t y (zero A) z ↔ z = zero A := by
      intro t y
      exact ⟨fun c => c.low bank₀.base (at_zero bank₀.base).symm,
        fun e => .inl ⟨(at_zero bank₀.base).symm,e⟩⟩
    rw [a,g,g]
  have same' := same.imp_right (fun h => hot.ord.1 _ h _ lt.1)
  have keep' : Retain f l₀ r x y k t t := same'.elim (fun h => .inr ⟨h,rfl⟩) Retain.low
  rw [a,hot.coord_same s tab rows bill bank₀ p hy keep'
    (pl.earlier hot.tab.words (.inl lt.1) n) (same'.imp_right Or.inl)]

#print axioms Burn.plain_position

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
