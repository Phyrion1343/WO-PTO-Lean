import OneYTruth.WeakTR.PortRowIndex

/-! §6.1. Lifting any position below a real letter. A lower point may still lie in the same stretched interval. -/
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
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem HasPlace.span (n : HasPlace f i y) (h : HasWords f d) (sz : SizeAt f y a) :
    Span (zero A) a i := by
  obtain ⟨_,_,t,_,_,l⟩ := n
  obtain ⟨_,u,p⟩ := sz
  obtain rfl := h.1 _ _ _ t u
  exact p.span l

theorem HasPlace.link (q : Link f i y x) (h : HasWords f d) (sz : SizeAt f y a) :
    Span (zero A) a i := (link_place q).span h sz
end

include src bill bank₀ next₀

theorem Position.predecessor (m : HasPlace f i y) (p : Position b homes tickets y i j)
    (pos : mem (zero A) v) (lt : mem v j) :
    ∃ k, HasPlace f k y ∧ Le k i ∧ Position b homes tickets y k v := by
  have oi := m.ord src.words
  rcases p with ⟨hy,t⟩|⟨h,rfl⟩
  · obtain ⟨a,sz,pa⟩ := (src.points y (show mem y d from by
      obtain ⟨_,_,l,_⟩ := m; exact src.full.domain l)).positive
    obtain ⟨w,r⟩ := bill.1.coord hy m bank₀.base oi
    have o := member_ord bank₀.cap (bill.1.boundary bank₀ hy m r)
    have h := t.upper bill.1 bank₀ hy m r
    obtain ⟨a',c⟩ := bill.1.coord hy (SizeAt.place sz ⟨pa,.inr rfl⟩) bank₀.base (by obtain ⟨_,_,w⟩ := sz; exact w.finish)
    have em := bill.1.embedding s src bank₀ next₀ hy sz c
    have l := em.bound (m.span src.words sz).2 ⟨(m.span src.words sz).2,r⟩
    obtain ⟨k,b,u⟩ := bill.1.cover s src bank₀ next₀ hy sz c
      ⟨pos,.inl (l.down em.finish (h.down o lt))⟩
    have mk := SizeAt.place sz b
    refine ⟨_,mk,?_,.inl ⟨hy,u⟩⟩
    rcases SetTree.Build.compare _ _ (mk.ord src.words) oi with e|e|e
    · exact .inl e
    · exact .inr e
    exact (opposite (h.ord o) (.inl lt) (u.strict s src bill.1 bank₀ next₀ hy mk t e)).elim
  exact ⟨v,m.earlier src.words (.inl lt) pos,.inl lt,.inr ⟨h,rfl⟩⟩

theorem Position.limits (m : HasPlace f i y) (p : Position b homes tickets y i j)
    (k : mem y homes) (sz : SizeAt f y a) (end₀ : Coord b tickets y a v) :
    InPort j v := by
  have em := bill.1.embedding s src bank₀ next₀ k sz end₀
  have t := (local_iff k).mp p
  have z := m.span src.words sz
  obtain ⟨w,r⟩ := bill.1.coord k m bank₀.base (m.ord src.words)
  exact ⟨t.pos s src bill.1 bank₀ next₀ k m,
    (t.upper bill.1 bank₀ k m r).chain (em.bound z.2 ⟨z.2,r⟩) em.finish⟩

#print axioms Position.predecessor
#print axioms Position.limits

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
