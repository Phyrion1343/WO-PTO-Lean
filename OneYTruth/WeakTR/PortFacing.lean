import OneYTruth.WeakTR.PortWordLow

/-! Word comparison for §§2.3 and 3.1. A common segment keeps both boundary positions. Only the marked part of the comparison is allowed to translate an external letter pointwise. -/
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

def Agrees (L : Class₂ A) (f a b y : Obj A) :=
  mem (triple a b y) f ∨ ∀ i, Span a b i → ∃ x, AtPos f i x ∧ L i (pair x y)

def Facing (L : Class₂ A) (f g : Obj A) :=
  ∀ a b y, mem (triple a b y) g → Agrees L f a b y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.refl (L : Class₂ A) (f : Obj A) : Facing L f f :=
  fun _ _ _ h => .inl h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.read (t : Facing L f g) (p : AtPos g i y) :
    ∃ x, AtPos f i x ∧ (x = y ∨ L i (pair x y)) := by
  obtain ⟨a,b,m,l⟩ := p
  rcases t _ _ _ m with h|h
  · exact ⟨_,⟨_,_,h,l⟩,.inl rfl⟩
  obtain ⟨x,k,v⟩ := h _ l
  exact ⟨x,k,.inr v⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.join (p : Facing L f g) (q : Facing L f' g')
    (a : Join f f' h) (b : Join g g' h') : Facing L h h' := by
  intro x y z u
  rcases (b _).mp u with l|l
  · rcases p _ _ _ l with v|v
    · exact .inl ((a _).mpr (.inl v))
    exact .inr (fun i m => (v i m).imp (fun _ h => ⟨a.read.mpr (.inl h.1),h.2⟩))
  rcases q _ _ _ l with v|v
  · exact .inl ((a _).mpr (.inr v))
  exact .inr (fun i m => (v i m).imp (fun _ h => ⟨a.read.mpr (.inr h.1),h.2⟩))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.cut (t : Facing L f g) (p : Word a b f) (q : Word c d g)
    (r : Restrict f u v h) (w : Restrict g u v h') (o : IsOrd v) :
    Facing L h h' := by
  intro i j y z
  obtain ⟨i',j',m,l⟩ := w.spec.mp z
  rcases t _ _ _ m with n|n
  · exact .inl (r.spec.mpr ⟨_,_,n,l⟩)
  refine .inr ?_
  intro k h
  obtain ⟨x,u,b⟩ := n _ (l.old ((q.limits m).2.2.ord q.finish) h)
  exact ⟨x,(r.at_pos p o).mpr ⟨l.new o h,u⟩,b⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.plug (p : Facing L f f') (q : Facing L g g') (c : Facing L h h')
    (a : Word (zero A) b h) (d₀ : Word (zero A) b h') (z : Le e b)
    (v : Plug f g h r e w) (u : Plug f' g' h' r e w') : Facing L w w' := by
  obtain ⟨_,_,i,j,k⟩ := v
  obtain ⟨_,_,i',j',k'⟩ := u
  exact (p.join (c.cut a d₀ i i' (z.ord a.finish)) j j').join q k k'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.splice (p : Facing L f f') (q : Facing L g g')
    (a : Word (zero A) d f) (a' : Word (zero A) d f')
    (b : Word (zero A) e g) (b' : Word (zero A) e g') (z : Le m d)
    (v : Splice f g m e w) (u : Splice f' g' m e w') : Facing L w w' := by
  obtain ⟨_,_,i,j,k⟩ := v
  obtain ⟨_,_,i',j',k'⟩ := u
  exact (p.cut a a' i i' (z.ord a.finish)).join (q.cut b b' j j' b.finish) k k'

#print axioms Facing.splice
#print axioms Facing.plug
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
