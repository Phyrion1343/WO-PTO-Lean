import OneYTruth.WeakTR.PortTicketRows

/-! §5.1. Agreement propagates down a high chain as far as the destination has the given position. -/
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


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem HasPlace.ord (p : HasPlace f i y) (h : HasWords f d) : IsOrd i := by
  obtain ⟨_,_,m,_,_,u⟩ := p
  obtain ⟨_,_,w⟩ := h.2 _ _ m
  exact (w.span u).2.ord w.finish

theorem HasPlace.pos (p : HasPlace f i y) (h : HasWords f d) : mem (zero A) i := by
  obtain ⟨_,_,m,_,_,u⟩ := p
  obtain ⟨_,_,w⟩ := h.2 _ _ m
  exact (w.span u).1

theorem HasPlace.earlier (p : HasPlace f j y) (h : HasWords f d) (q : Le i j)
    (n : mem (zero A) i) : HasPlace f i y := by
  obtain ⟨_,_,m,_,_,u⟩ := p
  obtain ⟨_,_,w⟩ := h.2 _ _ m
  exact SizeAt.place ⟨_,m,w⟩ ⟨n,q.chain (w.span u).2 w.finish⟩

theorem link_place (r : Link f j y x) : HasPlace f j y := by
  obtain ⟨_,p,q⟩ := r
  exact ⟨_,_,p,q⟩

theorem Booked.entry (p : Booked op b f homes tickets Θ₀ cap)
    (a : mem y homes) (h : mem b i) (l : HasPlace f i y) (t : Tick tickets y i m v) :
    mem m Θ₀ ∧ mem v cap ∧ (∃ j w, Register.Later j i ∧ Coord b tickets y j w ∧ op m (pair w v)) ∧
      ∀ n u, Tick tickets y i n u → n = m ∧ u = v := by
  obtain ⟨_,_,_,k,r,o,u⟩ := p y i a h l
  obtain ⟨rfl,rfl⟩ := u _ _ t
  exact ⟨k,r,o,u⟩
end

include src rows bill

theorem TicketRows.follow (hy : mem y homes) (p : Trace (Link f j) y x)
    (o : IsOrd j) (h : mem b i) (q : Le i j) (l : HasPlace f i x)
    (t : Tick tickets y i m v) : Tick tickets x i m v := by
  let S (u : Obj A) := mem u homes ∧ Tick tickets u i m v
  have low : Wide S := fun u => (Defined.arithmetic s (u.mem (.const _ homes))).and
    (tick_low s (.const _ _) u (.const _ _) (.const _ _) (.const _ _))
  have k := q.down o h
  have n : ¬mem j b := fun a => SetTree.irrefl _ (o.1 _ k _ a)
  have g : S x := by
    refine p.through s (S:=S) (src.inside j) (rows.2.1 _ hy).1 (link_low s _ _) low
      ⟨hy,t⟩ ?_
    rintro a u na edge path ne ⟨ha,t⟩
    have hu := (rows.2.2 _ _ _ (.inl (rows.2.1 _ ha).2.1.1) edge n).mp ha
    refine ⟨hu,bill.2.2 _ _ _ _ _ _ ha edge h q ?_ t⟩
    have r := path.tail s (src.inside j) na (link_low s _ _) (src.words.single _) edge ne
    rcases r.first s (src.inside j) (rows.2.1 _ hu).1 (link_low s _ _) with rfl|⟨_,e,_⟩
    · exact l
    exact (link_place e).earlier src.words q (l.pos src.words)
  exact g.2

#print axioms TicketRows.follow

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
