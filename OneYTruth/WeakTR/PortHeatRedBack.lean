import OneYTruth.WeakTR.PortHeatProjection

/-! The projected intervals exhaust the original interval. Each visible position comes from a definite raw position. -/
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

omit hot tab rows hs₀ tgt book red in
theorem position_unique (src : Frame d p₀ f l₀)
    (m : HasPlace f i y) (n : HasPlace f j y)
    (p : Position b homes tickets y i t) (q : Position b homes tickets y j t) : i = j := by
  rcases SetTree.Build.compare _ _ (m.ord src.words) (n.ord src.words) with l|l|l
  · exact (SetTree.irrefl _ (q.strict s src bill bank₀ next₀ n p l)).elim
  · exact l
  exact (SetTree.irrefl _ (p.strict s src bill bank₀ next₀ m q l)).elim

theorem Burn.red_back (posB : mem (zero A) b) (p : Image h k y v) (ord : Ordinary l₀ y)
    (ne : y ≠ x) (pl : HasPlace f i y) (pos : Position b homes tickets y i t) :
    ∃ j, RouteAt f l₀ r x y k i j ∧ Position b homes' tickets' v j t := by
  by_cases cy : Cone f l₀ r x y
  case neg =>
    have rt : RouteAt f l₀ r x y k i i := .inr ⟨cy,rfl⟩
    have pl' := (hot.route_place s p ord ne rt).mpr pl
    exact ⟨_,rt,(hot.plain_position s tab rows bill hs₀ bank₀ p pl' (.inl cy)).mpr pos⟩
  have hy := (rows.at_heat s hot.src (hot.member p) cy hot.fire.2.2.1).mpr (rows.1 _ red)
  have hv := (hs₀.at_image s hot.map p).mpr hy
  obtain ⟨_,sz,n⟩ := (hot.src.points _ (hot.member p)).positive
  obtain ⟨_,sz',_⟩ := (tgt.points _ (hot.map.bound s p)).positive
  have end₀ := SizeAt.place sz ⟨n,.inr rfl⟩
  obtain ⟨_,co⟩ := bill.1.coord hy end₀ bank₀.base (end₀.ord hot.src.words)
  have cn := ((hot.red_shift s tab rows bill bank₀ red p ord ne sz sz').2 hy _).mpr co
  have lim := pos.limits s hot.src bill bank₀ next₀ pl hy sz co
  obtain ⟨j,j₀,q⟩ := book.cover s tgt bank₀ next₀ hv sz' cn lim
  have jp := SizeAt.place sz' j₀
  obtain ⟨i',rt⟩ := Slide.total s hot.ord (hot.count p) hot.positive (jp.ord tgt.words)
  have z : RouteAt f l₀ r x y k i' j := .inl ⟨cy,rt⟩
  have v₀ : Position b homes' tickets' v j t := .inl ⟨hv,q⟩
  have g := hot.red_project s tab rows bill hs₀ tgt bank₀ next₀ book red posB p ord ne z jp v₀
  obtain rfl := position_unique s bill bank₀ next₀ hot.src pl
    ((hot.route_place s p ord ne z).mp jp) pos g
  exact ⟨_,z,v₀⟩

#print axioms Burn.red_back

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
