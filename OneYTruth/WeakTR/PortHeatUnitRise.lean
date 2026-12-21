import OneYTruth.WeakTR.PortHeatUnit

/-! Identifying the blue pivot after k repetitions with the next endpoint of the zero-price series. -/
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

omit hot tab rows bill
include bank₀ next₀

theorem ScaleData.unit_rise (blue : ¬mem x reds) (fin : mem k (omega A))
    (l : Register.Later k k') (t : Time F k' v) : Plus r' k v := by
  let P k := mem k (omega A) → ∀ j v, Register.Later k j → Time F j v → Plus r' k v
  have low : Wide P := by
    intro X Γ k a
    refine (Defined.arithmetic s (a.mem (.const _ (omega A)))).imp (allObj s ?_)
    intro Y Δ π l j q
    refine allObj s ?_
    intro Z Θ ρ m v t
    have b := a.comp ((l.trans m).ground B)
    have c := q.comp (m.ground B)
    exact (Register.later_def s b c).imp
      ((time_low s data₀.ser.code c t).imp (plus_low s (.const _ _) b t))
  obtain ⟨_,w,o⟩ := data₀.blue blue
  have all : ∀ k, P k := by
    refine Wide.induct s (P:=P) low ?_
    intro k ih m j v u q
    have ok := member_ord (omega_ord _) m
    rcases at_zero ok with rfl|nk
    · have step := data₀.unit bank₀ next₀ blue (Time.start data₀.ser) q u
      obtain rfl := later_same step w (q.ord data₀.ser) o
      exact sum_zero s o
    obtain ⟨_,l⟩ := precedes m nk
    obtain ⟨_,t,_⟩ := Time.total F m
    obtain ⟨_,p⟩ := plus s o ok
    have step := (ih _ l.1 ((omega_ord _).1 _ m _ l.1) _ _ l t).next s p l ok
    exact later_same step (data₀.unit bank₀ next₀ blue t q u) p.ord (q.ord data₀.ser) ▸ p
  exact all _ fin _ _ l t

include hot tab rows bill

theorem Burn.first_bill (p : Image h k y v) (hy : mem y homes)
    (cy : Cone f l₀ r x y) (q : ShiftRow r k r j) (pl : HasPlace W₀ j v) :
    Billed op b tickets' v j := by
  have rt : Retain f l₀ r x y k r j := .inl ⟨cy,q⟩
  have old := (hot.keep_place s p cy.1 rt).mp pl
  have br := hot.pivot_high s rows p hy cy
  obtain ⟨m,w,tick,n,mv,_⟩ := bill.1 _ _ hy br old
  have fin := ((hot.map.eq _ _ _).mp p).1.up (omega_ord _) hot.map.copies
  obtain ⟨_,t,_⟩ := Time.total F fin
  obtain ⟨_,h⟩ := plus s hot.ord (hot.count p)
  obtain rfl := ShiftRow.single s (hot.count p) q (ShiftRow.up s h hot.ord)
  obtain ⟨_,l,c₀⟩ := hot.border s tab rows bill data₀ p hy cy (.inr rfl) h t pl
  have inter : Interior f l₀ r x y := ⟨cy,by
    rintro rfl
    exact SetTree.irrefl _ ((height_place hot.fire.2.2.1 hot.src.words).mp old).2⟩
  by_cases red : mem x reds
  · exact ⟨_,_,(hot.retained s tab p pl rt).mpr
      ⟨n,mv,_,tick,.inr ⟨.inr (.inr red),rfl⟩⟩,_,_,l,c₀,
      data₀.red red _ _ _ (hot.member p) inter tick _ _ t⟩
  have price := (bill.2.1 _ _ _ _ _ hy br old tick ⟨cy.2,hot.fire.2.2.1⟩).1 red
  have base := bill.blue_base s hot.src rows bank₀ next₀ ⟨data₀.home,red⟩ hot.fire.2.2.1
    (hot.member p) inter data₀.size data₀.pos data₀.last (.inr ⟨br,_,tick⟩)
  obtain ⟨m₁,step,o⟩ := data₀.blue red
  obtain rfl := later_same base step (member_ord bank₀.cap mv) o
  obtain ⟨_,u,n'⟩ := Register.next_index fin
  obtain ⟨_,t',_⟩ := Time.total F n'
  have w' := data₀.unit_rise s bank₀ next₀ red fin u t'
  have op' := Time.step data₀.ser t t' u
  rw [m₁,← price] at op'
  exact ⟨_,_,(hot.retained s tab p pl rt).mpr
    ⟨n,data₀.paid t',_,tick,.inl ⟨cy,.inr rfl,red,ShiftRow.up s w' o⟩⟩,_,_,l,c₀,op'⟩

#print axioms Burn.first_bill

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
