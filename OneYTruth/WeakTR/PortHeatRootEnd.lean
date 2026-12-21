import OneYTruth.WeakTR.PortHeatRedBack

/-! Equation (14). At a positive root copy the last compressed endpoint is exactly the common seam F(k). -/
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

omit bill in
theorem Burn.root_end (p : Image h k x v) (l : Register.Later k' k)
    (t : Time F k w) (a₀ : Plus r k' i) (q : Image h k' x v') :
    SizeAt W₀ v i ∧ Owned W₀ v v' i ∧ Coord b tickets' v i w := by
  obtain ⟨sz,own⟩ := hot.head s p l q a₀
  have br := hot.pivot_high s rows p data₀.home hot.fire.root
  have pos := SizeAt.place sz ⟨a₀.le.down a₀.ord hot.positive,.inr rfl⟩
  have u := (hot.fresh s tab p pos hot.fire.root ⟨_,l.1,a₀⟩).mpr
    ⟨data₀.small,data₀.paid t,rfl,_,_,l.1,a₀,l,t⟩
  exact ⟨sz,own,.inr ⟨a₀.le.down a₀.ord br,_,u⟩⟩

omit tab rows bill data₀ [Nonempty R] in
theorem Burn.first_word (p : Image h (zero A) y v) (q : lookup f y w) :
    lookup W₀ v w :=
  (hot.fixed s p q (.inl rfl)).2

omit tab rows bill data₀ [Nonempty R] in
theorem Burn.first_size (p : Image h (zero A) y v) :
    SizeAt W₀ v i ↔ SizeAt f y i := by
  obtain ⟨_,q⟩ := hot.src.word (hot.member p)
  have t := hot.first_word s p q
  constructor
  · rintro ⟨_,m,w⟩
    obtain rfl := hot.tab.full.single m t
    exact ⟨_,q,w⟩
  rintro ⟨_,m,w⟩
  obtain rfl := hot.src.full.single m q
  exact ⟨_,t,w⟩

omit tab rows bill data₀ [Nonempty R] in
theorem Burn.first_mirror (p : Image h (zero A) y v) : Mirror f W₀ h (zero A) y v := by
  obtain ⟨_,q⟩ := hot.src.word (hot.member p)
  obtain ⟨u,t⟩ := hot.fixed s p q (.inl rfl)
  exact Copied.mirror ⟨_,_,q,t,u⟩ hot.src.words hot.tab.words

#print axioms Burn.root_end

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
