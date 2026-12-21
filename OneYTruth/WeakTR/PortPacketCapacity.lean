import OneYTruth.WeakTR.PortPacketRest

/-! Recover each chip's actual new capacity from the frame; t retains just its first position. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem whole_unique (p : Uniform (zero A) c (Addr x) v)
    (q : Uniform (zero A) c (Addr x) w) : v = w := by
  apply Word.ext p.1 q.1
  intro i a b y
  constructor
  · intro h
    obtain ⟨rfl,rfl,rfl⟩ := p.segment h.1
    exact q.2 _ h.2
  intro h
  obtain ⟨rfl,rfl,rfl⟩ := q.segment h.1
  exact p.2 _ h.2

variable (src : Frame d p₀ f l₀) (r₀ : Rest d p₀ f l₀ r k₀ z)
include src r₀

theorem Rest.chip (n : Span r z i) (h : Chip l₀ i) (ht : HeightAt f r c)
    (q : lookup f i v) : Uniform (zero A) c (Addr r) v := by
  have m := n.2.up src.tree.ord r₀.1.1
  obtain ⟨y,e,_,u,⟨_,l,t⟩,k⟩ := src.chip m h
  obtain rfl := src.full.single l q
  have pe : mem (zero A) e := by
    obtain ⟨o,_,_,a⟩ := u
    exact Le.up (at_zero (member_ord o a.1)).symm o a.1
  have m₀ := (k _ _).mpr ⟨⟨pe,.inr rfl⟩,rfl⟩
  obtain rfl := (r₀.2 i _ n q).only ((Link.address src.words q).mp m₀)
  obtain rfl := HeightAt.unique src.words u ht
  exact (r₀.2 i _ n q).exact t

theorem Rest.exit (n : Span r z i) (h : Kind l₀ i (exitT A))
    (q : lookup f i v) : Uniform (zero A) (tag₁ A) (Addr r) v := by
  obtain ⟨_,_,_,⟨_,l,t⟩,_⟩ := src.exitT (n.2.up src.tree.ord r₀.1.1) h
  obtain rfl := src.full.single l q
  exact (r₀.2 i _ n q).exact t

theorem Rest.word (n : Span r z i) (q : lookup f i v) (ht : HeightAt f r c) :
    (Chip l₀ i ∧ Uniform (zero A) c (Addr r) v) ∨
    (Kind l₀ i (exitT A) ∧ Uniform (zero A) (tag₁ A) (Addr r) v) := by
  rcases (r₀.1.2.1.empty (member_ord src.tree.ord r₀.1.1) n).2 with k|k
  · exact .inl ⟨k,r₀.chip src n k ht q⟩
  exact .inr ⟨k,r₀.exit src n k q⟩
end

#print axioms Rest.word

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
