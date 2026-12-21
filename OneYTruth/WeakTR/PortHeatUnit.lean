import OneYTruth.WeakTR.PortHeatBorder

/-! At zero price the real-indexed series advances by exactly one on each successor, internally in the given model. -/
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
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ScaleData.unit (blue : ¬mem x reds) (q : Time F i v) (q' : Time F j w)
    (lt : Register.Later i j) : Register.Later v w := by
  have u := Time.step data₀.ser q q' lt
  have n := bank₀.ord.1 _ next₀.1 _ data₀.small
  rw [(data₀.blue blue).1] at u n
  exact ((bank₀.rule _ n _ _).mp u).unit (q.ord data₀.ser)

theorem ScaleData.unit_sum (blue : ¬mem x reds) (fin : mem k (omega A)) (t : Time F k v) :
    Plus z k v := by
  let P k := mem k (omega A) → ∀ v, Time F k v → Plus z k v
  have low : Wide P := by
    intro X Γ k a
    refine (Defined.arithmetic s (a.mem (.const _ (omega A)))).imp (allObj s ?_)
    intro Y Δ π l v q
    have b := a.comp (l.ground B)
    exact (time_low s data₀.ser.code b q).imp (plus_low s (.const _ _) b q)
  have oz := (Time.start data₀.ser).ord data₀.ser
  have all : ∀ k, P k := by
    refine Wide.induct s (P:=P) low ?_
    intro k ih m v q
    have ok := member_ord (omega_ord _) m
    rcases at_zero ok with rfl|nk
    · exact Time.single F (Time.start data₀.ser) q ▸ sum_zero s oz
    obtain ⟨_,l⟩ := precedes m nk
    have n := (omega_ord _).1 _ m _ l.1
    obtain ⟨_,t,_⟩ := Time.total F n
    obtain ⟨_,p⟩ := plus s oz ok
    have step := (ih _ l.1 n _ t).next s p l ok
    exact later_same step (data₀.unit bank₀ next₀ blue t q l) p.ord (q.ord data₀.ser) ▸ p
  exact all _ fin _ t

omit data₀ next₀ s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem free_step (n : mem (zero A) Θ₁) (l : mem i cap)
    (t : Register.Later i j) (o : IsOrd j) : mem j cap ∧ op (zero A) (pair i j) := by
  obtain ⟨_,m,p⟩ := bank₀.inside _ n _ l
  have h := (bank₀.rule _ n _ _).mp p
  obtain rfl := later_same t (h.unit (member_ord bank₀.cap l)) o h.1
  exact ⟨m,p⟩

#print axioms ScaleData.unit_sum

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
