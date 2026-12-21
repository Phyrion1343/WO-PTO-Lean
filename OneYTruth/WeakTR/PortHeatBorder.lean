import OneYTruth.WeakTR.PortHeatScale

/-! At the boundary c+i the previous endpoint has coordinate F(i). This includes the junction with the retained first row. -/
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

omit hot tab rows bill s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ScaleData.paid (q : Time F i w) : mem w cap := by
  obtain ⟨_,_,rfl⟩ := q
  exact data₀.safe _

theorem Burn.border (p : Image h k y v) (hy : mem y homes) (cy : Cone f l₀ r x y)
    (lk : Le k' k) (j₀ : Plus r k' j) (t : Time F k' w) (pl : HasPlace W₀ j v) :
    ∃ i, Register.Later i j ∧ Coord b tickets' v i w := by
  have ok := lk.ord (hot.count p)
  rcases at_zero ok with rfl|nk
  · obtain rfl := j₀.zero_right
    have eq := Time.single F t (Time.start data₀.ser)
    subst w
    have old := SizeAt.place data₀.size ⟨data₀.pos,.inr rfl⟩
    have co : Coord b tickets y a z := by
      obtain ⟨_,c⟩ := bill.1.coord hy
        ((hot.keep_place s p cy.1 (.low data₀.step.1)).mp
          (pl.earlier hot.tab.words (.inl data₀.step.1) data₀.pos)) (member_ord hot.ord
            (hot.pivot_high s rows p hy cy)) (member_ord hot.ord data₀.step.1)
      have g := bill.align s hot.src rows hy cy.2 hot.ord (.inl data₀.step.1) old c
      exact bill.1.single data₀.home old (member_ord hot.ord (hot.pivot_high s rows p hy cy))
        g data₀.last ▸ c
    have q := (hot.keep_place s p cy.1 (.low data₀.step.1)).mp
      (pl.earlier hot.tab.words (.inl data₀.step.1) data₀.pos)
    exact ⟨_,data₀.step,hot.plain_coord s tab rows bill p hy q (.inr data₀.step.1) co⟩
  have fin := ((hot.map.eq _ _ _).mp p).1.up (omega_ord _) hot.map.copies
  obtain ⟨_,l⟩ := precedes (lk.up (omega_ord _) fin) nk
  have m := lk.down (hot.count p) l.1
  obtain ⟨_,q⟩ := plus s hot.ord (member_ord ok l.1)
  have step := q.next s j₀ l ok
  have pos := pl.earlier hot.tab.words (.inl step.1) (q.le.down q.ord hot.positive)
  have a := (hot.fresh s tab p pos cy ⟨_,m,q⟩).mpr
    ⟨data₀.small,data₀.paid t,rfl,_,_,m,q,l,t⟩
  exact ⟨_,step,.inr ⟨q.le.down q.ord (hot.pivot_high s rows p hy cy),_,a⟩⟩

theorem Burn.add_bill (p : Image h k y v) (hy : mem y homes)
    (cy : Cone f l₀ r x y) (ins : Insert r k j) (pl : HasPlace W₀ j v) :
    Billed op b tickets' v j := by
  obtain ⟨_,lt,a⟩ := ins
  have fin := ((hot.map.eq _ _ _).mp p).1.up (omega_ord _) hot.map.copies
  have n := (omega_ord _).1 _ fin _ lt
  obtain ⟨_,l,n'⟩ := Register.next_index n
  obtain ⟨_,t,_⟩ := Time.total F n
  obtain ⟨_,t',_⟩ := Time.total F n'
  obtain ⟨_,b,c⟩ := hot.border s tab rows bill data₀ p hy cy (.inl lt) a t pl
  exact ⟨_,_,(hot.fresh s tab p pl cy ⟨_,lt,a⟩).mpr
    ⟨data₀.small,data₀.paid t',rfl,_,_,lt,a,l,t'⟩,
    _,_,b,c,Time.step data₀.ser t t' l⟩

#print axioms Burn.border
#print axioms Burn.add_bill

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
