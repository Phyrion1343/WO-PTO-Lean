import OneYTruth.WeakTR.PortBands

/-! §6.1. No gap or overlap in the actual stretched interval, even when A is a limit. -/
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

variable (hy : mem y homes)
include book bank₀ hy

include next₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Booked.at_end (h : HasPlace f i y) (u : Coord b tickets y i w) :
    Fiber b tickets y i w := by
  rcases u with ⟨l,rfl⟩|⟨m,_,q⟩
  · exact .inl ⟨l,rfl⟩
  obtain ⟨_,_,r,p,_,z⟩ := book.gap bank₀ next₀ hy h m q
  exact .inr ⟨m,_,_,_,r,p,.inr ⟨m,_,q⟩,z,.inr rfl⟩

include src

theorem Fiber.place (sz : SizeAt f y a) (end₀ : Coord b tickets y a v)
    (m : InPort i a) (p : Fiber b tickets y i j) :
    Place (Stretch b tickets y a) a i j := by
  have em := book.embedding s src bank₀ next₀ hy sz end₀
  have h := SizeAt.place sz m
  have oa : IsOrd a := by obtain ⟨_,_,w⟩ := sz; exact w.finish
  obtain ⟨z,c⟩ := book.coord hy h bank₀.base (Le.ord m.2 oa)
  have l := p.upper book bank₀ hy h c
  refine ⟨m,?_⟩
  intro i' j' r q
  have o := (em.bound r q).ord em.finish
  rcases SetTree.Build.compare _ _ (r.ord oa) (Le.ord m.2 oa) with n|n|n
  · have k := p.lower s src book bank₀ next₀ hy h q.2 n
    exact ⟨iff_of_true n k,iff_of_false (fun v => opposite (r.ord oa) v n)
      (fun v => opposite o v k)⟩
  · subst i'
    obtain rfl := em.single (show Stretch b tickets y a i z from ⟨m.2,c⟩) q
    exact ⟨iff_of_false (SetTree.irrefl _) (opposite o l),iff_of_true (.inr rfl) l⟩
  have k := l.up o (em.lt r ⟨m.2,c⟩ q n)
  exact ⟨iff_of_false (opposite (r.ord oa) (.inl n)) (opposite o (.inl k)),
    iff_of_true (.inl n) (.inl k)⟩

theorem Booked.cover (sz : SizeAt f y a) (end₀ : Coord b tickets y a v)
    (l : InPort j v) : ∃ i, InPort i a ∧ Fiber b tickets y i j := by
  have cm := book.cuts s src bank₀ next₀ hy sz end₀
  obtain ⟨i,n,p⟩ := cm.onto _ l
  have h := SizeAt.place sz n
  obtain ⟨w,c⟩ := book.coord hy h bank₀.base (h.ord src.words)
  have le := ((p _ _ n.2 ⟨n.2,c⟩).2.mp (.inr rfl))
  refine ⟨_,n,?_⟩
  rcases c with ⟨k,rfl⟩|⟨k,_,q⟩
  · refine .inl ⟨k,?_⟩
    rcases le with m|m
    · have b₀ : Le j a := .inl (Le.down n.2 (by obtain ⟨_,_,r⟩ := sz; exact r.finish) m)
      have low : Coord b tickets y j j := .inl ⟨.inl (Le.down k bank₀.base m),rfl⟩
      exact (SetTree.irrefl _ ((p _ _ b₀ ⟨b₀,low⟩).1.mp m)).elim
    exact m
  obtain ⟨_,_,r,t,_,_⟩ := book.gap bank₀ next₀ hy h k q
  have m := Le.chain (.inl r.1) n.2 (by obtain ⟨_,_,u⟩ := sz; exact u.finish)
  exact .inr ⟨k,_,_,_,r,t,.inr ⟨k,_,q⟩,(p _ _ m ⟨m,t⟩).1.mp r.1,le⟩

#print axioms Booked.cover
#print axioms Fiber.place

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
