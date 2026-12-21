import OneYTruth.WeakTR.PortPacketNapLow

/-! No real payment or split can cut strictly inside a sleeping prefix. -/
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

theorem Nap.bounds (p : Nap p₀ l₀ r k₀ z) (o : IsOrd z) (h : Span r z v)
    (k : lookup p₀ v j) (single : Single (lookup p₀)) : Le r j := by
  obtain ⟨_,i,y,t,⟨l,n,t₀,a,b,c,_⟩,u,m,h⟩ := p.item o h
  rcases h with rfl|rfl|rfl
  · exact .inr (single a k)
  · have oi := member_ord (member_ord (m.ord o) t₀.1) n.1
    exact .inl (single b k ▸ u.up oi l.1)
  have oy := member_ord (m.ord o) t₀.1
  exact .inl (single c k ▸ oy.1 _ n.1 _ (u.up (member_ord oy n.1) l.1))

variable (src : Frame d p₀ f l₀) (nap : Sleeping d p₀ l₀ r k₀ z)
include src nap

theorem Sleeping.off (q : Span r z v) : ¬Ordinary l₀ v := by
  intro h
  rcases (nap.2.1.empty (member_ord src.tree.ord nap.1) q).2 with p|p
  · exact Ordinary.off_chip src.data.single h p rfl
  exact Ordinary.off_exit src.data.single h p rfl

theorem Sleeping.cut (q : Ordinary l₀ x) : ¬Span r z x :=
  fun p => nap.off src p q

theorem Sleeping.split (q : Exposed d p₀ l₀ x m) : ¬Span r z x := by
  intro l
  have g := (nap.2.1.empty (member_ord src.tree.ord nap.1) l).1
  obtain rfl := MarkAt.unique src.data.single q.2.1 g
  exact SetTree.irrefl _ q.2.2.1

theorem Sleeping.no_target (q : Link f j i x) : ¬Span r z x :=
  nap.cut src (src.targets.target q)

theorem Sleeping.after (n : mem x d) (cut : ¬Span r z x) (r₀ : mem r x) : mem z x := by
  rcases SetTree.Build.compare _ _ (member_ord src.tree.ord nap.1)
    (member_ord src.tree.ord n) with l|l|l
  · exact l
  · exact (cut ⟨r₀,.inr l.symm⟩).elim
  exact (cut ⟨r₀,.inl l⟩).elim

omit src in
theorem Sleeping.zero (q : k₀ = 0) : z = r := by
  subst k₀
  exact nap.2.1
end

#print axioms Sleeping.split

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
