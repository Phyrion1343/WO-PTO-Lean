import OneYTruth.WeakTR.PortHeatCoverage

/-! The common data for the succession of inserted tickets. Red absorption and blue unit width use the same predecessor rule. -/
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


structure ScaleData (F : N → Obj A) (op : Class₂ A)
    (b d f l homes reds tickets Θ₀ cap x r r' m₀ a v : Obj A) : Prop where
  home : mem x homes
  size : SizeAt f x a
  step : Register.Later a r
  pos : mem (zero A) a
  last : Coord b tickets x a v
  small : mem m₀ Θ₀
  ser : Series op m₀ v F
  safe : ∀ n, mem (F n) cap
  blue : ¬mem x reds → m₀ = zero A ∧ Register.Later v r' ∧ IsOrd r'
  red : mem x reds → ∀ y t w, mem y d → Interior f l r x y → Tick tickets y r t w →
    ∀ i z, Time F i z → op t (pair z w)

def Planned (F : N → Obj A) (op : Class₂ A)
    (b d f l homes reds tickets Θ₀ cap x r r' m₀ : Obj A) :=
  mem x homes → ∃ a v, ScaleData F op b d f l homes reds tickets Θ₀ cap x r r' m₀ a v

def Billed (op : Class₂ A) (b tickets v j : Obj A) := ∃ m w,
  Tick tickets v j m w ∧ ∃ i z, Register.Later i j ∧ Coord b tickets v i z ∧ op m (pair z w)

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

theorem Burn.plain_coord (p : Image h k y v) (hy : mem y homes) (pl : HasPlace f i y)
    (a : ¬Cone f l₀ r x y ∨ mem i r) (co : Coord b tickets y i w) :
    Coord b tickets' v i w := by
  rcases co with t|⟨hi,_,tick⟩
  · exact .inl t
  obtain ⟨n,m,_⟩ := bill.1.entry hy hi pl tick
  have t : Retain f l₀ r x y k i i := a.elim (fun e => .inr ⟨e,rfl⟩) Retain.low
  have nv := (hot.keep_place s p (.inl (rows.2.1 _ hy).2.1.1) t).mpr pl
  exact .inr ⟨hi,_,(hot.retained s tab p nv t).mpr
    ⟨n,m,_,tick,.inr ⟨a.imp_right Or.inl,rfl⟩⟩⟩

theorem Burn.plain_bill (posB : mem (zero A) b) (p : Image h k y v) (hy : mem y homes) (hi : mem b i)
    (pl : HasPlace W₀ i v) (a : ¬Cone f l₀ r x y ∨ mem i r) : Billed op b tickets' v i := by
  have t : Retain f l₀ r x y k i i := a.elim (fun e => .inr ⟨e,rfl⟩) Retain.low
  have src := (hot.keep_place s p (.inl (rows.2.1 _ hy).2.1.1) t).mp pl
  obtain ⟨_,_,tick,n,m,⟨_,_,l,c,o⟩,_⟩ := bill.1 _ _ hy hi src
  have pos := Le.down (l.2 _ hi) (member_ord (src.ord hot.src.words) l.1)
    posB
  refine ⟨_,_,(hot.retained s tab p pl t).mpr
    ⟨n,m,_,tick,.inr ⟨a.imp_right Or.inl,rfl⟩⟩,_,_,l,?_,o⟩
  apply hot.plain_coord s tab rows bill p hy _ (a.imp_right (fun h => hot.ord.1 _ h _ l.1)) c
  exact src.earlier hot.src.words (.inl l.1) pos

#print axioms Burn.plain_bill

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
