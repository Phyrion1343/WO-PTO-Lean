import OneYTruth.WeakTR.PortHeatHigher

/-! Internal induction over all rows of a copied column constructs a valid booking at every high position. -/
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

omit hot tab rows bill in
theorem billed_low (wide : WRel op) (b₀ : Shown B Γ p) (t₀ : Shown B Γ q) (v₀ : Shown B Γ l) (j₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Billed op (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (tick_low s (t₀.comp ((m1.trans m2).ground B)) (v₀.comp ((m1.trans m2).ground B)) (j₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (by
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        refine exObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.and (Register.later_def s (h3.comp (m4.ground B)) (j₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))
          (Defined.and (coord_low s (b₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (v₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h3.comp (m4.ground B)) h4)
          (wide (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h4.pair (h2.comp ((m3.trans m4).ground B)))))))))


include bank₀ next₀
variable (plan : Planned F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀)
    (positive : mem (zero A) b)
include plan positive
theorem Burn.billed (p : Image h k y v) (hy : mem y homes) (hi : mem b j)
    (pl : HasPlace W₀ j v) : Billed op b tickets' v j := by
  let P j := mem b j → HasPlace W₀ j v → Billed op b tickets' v j
  have low : Wide P := by
    intro X Γ j z
    exact (Defined.arithmetic s ((Expr.const _ b).mem z)).imp
      ((place_low s (.const _ _) z (.const _ _)).imp
      (billed_low s bank₀.wide (.const _ _) (.const _ _) (.const _ _) z))
  refine Wide.induct s (P:=P) low ?_ j hi pl
  intro j ih hj place
  by_cases cy : Cone f l₀ r x y
  case neg => exact hot.plain_bill s tab rows bill positive p hy hj place (.inl cy)
  obtain ⟨_,_,plan₀⟩ := plan ((rows.at_heat s hot.src (hot.member p) cy hot.fire.2.2.1).mp hy)
  rcases hot.classify s p (place.ord hot.tab.words) with ⟨_,t⟩|⟨i,t⟩
  · exact hot.add_bill s tab rows bill plan₀ p hy cy t place
  have q := (t.resolve_right (fun h => h.1 cy)).2
  have oi := ((hot.keep_place s p cy.1 t).mp place).ord hot.src.words
  rcases SetTree.Build.compare _ _ oi hot.ord with l|rfl|l
  · obtain rfl := t.route.low hot.ord l
    exact hot.plain_bill s tab rows bill positive p hy hj place (.inr l)
  · exact hot.first_bill s tab rows bill bank₀ next₀ plan₀ p hy cy q place
  exact hot.higher_bill s tab rows bill bank₀ next₀ plan₀ p hy cy l q place ih

include hs₀
theorem Burn.booked : Booked op b W₀ homes' tickets' Θ₀ cap := by
  intro v j a hi pl
  obtain ⟨_,_,p,hy⟩ := (hs₀ _).mp a
  obtain ⟨_,_,t,h⟩ := hot.billed s tab rows bill bank₀ next₀ plan positive p hy hi pl
  obtain ⟨n,m,_⟩ := (tab p pl).mp t
  exact ⟨_,_,t,n,m,h,fun _ _ u => hot.unique s tab rows bill p hy hi pl t u⟩

include rs₀ tgt
theorem Burn.ticketRows (st : Staff k₀ d p₀ f l₀ reds) (vis : ¬Dormant k₀ d p₀ f l₀ reds u)
    (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
    (blue : ¬mem x reds → m₀ = zero A) (red : mem x reds → RedPrice cost p₀ l₀ u m₀) :
    TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap :=
  ⟨hot.booked s tab rows bill hs₀ bank₀ next₀ plan positive,
    hot.covers s tab rows bill hs₀ rs₀ tgt st vis mrk mrk' bk blue red,
    hot.agrees s tab rows bill hs₀⟩

#print axioms Burn.ticketRows

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
