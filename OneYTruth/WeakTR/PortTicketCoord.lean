import OneYTruth.WeakTR.PortTicketTrace

/-! §5.1, (9). Coordinates are unique, bounded, and strictly increasing, including a limit initial length. -/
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


variable (src : Frame d p₀ f l₀) (book : Booked op b f homes tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

include book
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Booked.coord (hy : mem y homes) (l : HasPlace f i y) (o : IsOrd b)
    (h : IsOrd i) : ∃ v, Coord b tickets y i v := by
  rcases SetTree.Build.compare _ _ h o with u|u|u
  · exact ⟨_,.inl ⟨.inl u,rfl⟩⟩
  · exact ⟨_,.inl ⟨.inr u,rfl⟩⟩
  obtain ⟨_,_,r,_⟩ := book y i hy u l
  exact ⟨_,.inr ⟨u,_,r⟩⟩

theorem Booked.single (hy : mem y homes) (l : HasPlace f i y) (o : IsOrd b)
    (p : Coord b tickets y i v) (q : Coord b tickets y i w) : v = w := by
  rcases p with ⟨m,rfl⟩|⟨m,_,t⟩ <;> rcases q with ⟨n,rfl⟩|⟨n,_,r⟩
  · rfl
  · exact (opposite o m n).elim
  · exact (opposite o n m).elim
  exact ((book.entry hy m l t).2.2.2 _ _ r).2.symm

include bank₀

theorem Booked.boundary (hy : mem y homes) (l : HasPlace f i y)
    (p : Coord b tickets y i v) : mem v cap := by
  rcases p with ⟨m,rfl⟩|⟨m,_,t⟩
  · exact m.up bank₀.cap bank₀.start
  exact (book.entry hy m l t).2.1

include next₀
theorem Booked.gap (hy : mem y homes) (l : HasPlace f i y)
    (h : mem b i) (t : Tick tickets y i m v) :
    ∃ j w, Register.Later j i ∧ Coord b tickets y j w ∧ op m (pair w v) ∧ mem w v := by
  obtain ⟨n,_,⟨_,_,r,p,q⟩,_⟩ := book.entry hy h l t
  exact ⟨_,_,r,p,q,((bank₀.rule _ (bank₀.ord.1 _ next₀.1 _ n) _ _).mp q).2.1⟩
end

include src bank₀ next₀
theorem Booked.strict (hy : mem y homes) (l : HasPlace f j y)
    (p : Coord b tickets y i v) (q : Coord b tickets y j w) (ij : mem i j) :
    mem v w := by
  let P (j : Obj A) := ∀ w, HasPlace f j y → Coord b tickets y j w → mem i j → mem v w
  have low : Wide P := by
    intro X Γ a a₀
    refine allObj s ?_
    intro Y Δ π n z z₀
    let k := a₀.comp (n.ground B)
    exact (place_low s (.const _ f) k (.const _ y)).imp
      ((coord_low s (.const _ b) (.const _ tickets) (.const _ y) k z₀).imp
      (Defined.arithmetic s (((Expr.const _ i).mem k).imp ((Expr.const _ v).mem z₀))))
  refine Wide.induct s (P:=P) low ?_ j w l q ij
  rintro z ih a t (⟨n,rfl⟩|⟨n,m,h⟩) r
  · rcases p with ⟨_,rfl⟩|⟨u,_⟩
    · exact r
    exact (SetTree.irrefl _ (bank₀.base.1 _ (n.down bank₀.base r) _ u)).elim
  obtain ⟨k,r',u,g,_,b'⟩ := book.gap bank₀ next₀ hy t n h
  have ok := member_ord (t.ord src.words) u.1
  rcases u.2 _ r with t'|rfl
  · have tk := t.earlier src.words (.inl u.1)
      (Le.up (at_zero (member_ord ok t')).symm ok t')
    exact (member_ord bank₀.cap (book.entry hy n t h).2.1).1 _ b' _
      (ih _ u.1 _ tk g t')
  rcases p with ⟨d,rfl⟩|⟨d,m',p'⟩
  · rcases g with ⟨_,rfl⟩|⟨a,_⟩
    · exact b'
    exact (opposite bank₀.base d a).elim
  have tk := t.earlier src.words (.inl u.1) (Le.up (at_zero bank₀.base).symm ok d)
  exact (book.single hy tk bank₀.base g (.inr ⟨d,m',p'⟩)) ▸ b'

#print axioms Booked.strict

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
