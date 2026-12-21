import OneYTruth.WeakTR.PortTemplateLow

/-! No recutting: the retained formal window and both adjacent tables are unique. -/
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

theorem Window.end_at (p : Window e w r f g) (q : Word (zero A) d w) :
    Word e d g ∧ Le e d := by
  obtain ⟨l,t,⟨_,a,_⟩,_,b,h⟩ := p
  obtain ⟨_,v,z⟩ := plug s t.1 a b.1 (.inl l) (.inr rfl)
  obtain rfl := h.unique z
  obtain rfl := word_length q v
  exact ⟨a,a.order⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Window.arity (p : Window e w r f g) : AtPos w e (formal A) :=
  p.formal_at.mpr ⟨p.1,.inr rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Window.start (p : Window e w r f g) (q : Window e w r' f' g') : r = r' := by
  have o := (Exists.choose_spec p.2.2.2).1.1.finish
  rcases SetTree.Build.compare _ _ (member_ord o p.1) (member_ord o q.1) with n|n|n
  · exact (SetTree.irrefl _
      (q.formal_at.mp (p.formal_at.mpr ⟨n,.inl q.1⟩)).1).elim
  · exact n
  exact (SetTree.irrefl _
    (p.formal_at.mp (q.formal_at.mpr ⟨n,.inl p.1⟩)).1).elim

theorem Window.unique (p : Window e w r f g) (q : Window e w r' f' g')
    (h : Word (zero A) d w) : r = r' ∧ f = f' ∧ g = g' := by
  obtain rfl := p.start q
  have a := (p.end_at s h).1
  have b := (q.end_at s h).1
  obtain ⟨n,k,_,_,v,t⟩ := p
  obtain ⟨_,l,_,_,v',t'⟩ := q
  refine ⟨rfl,?_,?_⟩
  · apply k.1.eq_of_inclusion l.1
    intro z m
    obtain ⟨_,_,_,rfl,_,u,y⟩ := k.1.bounded _ m
    exact ((t'.front_segment v'.1 b (.inr rfl) (.inl n) y).mp
      ((t.front_segment v.1 a (.inr rfl) (.inl n) y).mpr ⟨m,u,.inr rfl⟩)).1
  apply a.eq_of_inclusion b
  intro z m
  obtain ⟨_,_,_,rfl,p,u,_⟩ := a.bounded _ m
  have i := p.up ((a.limits m).2.2.ord a.finish) u
  exact ((t'.private_segment v'.1 l.1 (.inr rfl) (.inl n) i).mp
    ((t.private_segment v.1 k.1 (.inr rfl) (.inl n) i).mpr ⟨m,u,.inr rfl⟩)).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem PrivateTail.unchanged (p : AllPrivate g) (h : Word e d g) :
    Transport Eq K g g := by
  intro z
  have n {a b x} (m : mem (triple a b x) g) (y) : x ≠ Addr y :=
    fun l => p.no_addr ⟨_,_,l ▸ m,(h.limits m).2.1,.inr rfl⟩
  constructor
  · intro m
    obtain ⟨_,_,_,rfl,_⟩ := h.bounded _ m
    exact ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,.inr ⟨n m,rfl⟩⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,q⟩
  rw [q.off (n m)]
  exact m

#print axioms Window.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
