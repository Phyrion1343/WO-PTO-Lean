import OneYTruth.WeakTR.PortRehangBottom

/-! The root of type A is formed by a formal prefix and ONE frozen segment, with pivot r. Its table distinguishes R and star without splitting the retained interval. -/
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

def Uniform (d e y f : Obj A) :=
  Word d e f ∧ ∀ i, Span d e i → Part f i d e y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem uniform (o : IsOrd e) (q : Le d e) (x : Obj A) :
    ∃ f, Uniform d e x f := by
  rcases q with p|rfl
  · obtain ⟨_,w,h,_⟩ := constant o p x
    exact ⟨_,w,h⟩
  exact ⟨_,empty_word o,fun i z => (opposite o z.2 z.1).elim⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Uniform.segment (w : Uniform d e y f) (m : mem (triple a b x) f) :
    a = d ∧ b = e ∧ x = y := by
  have l : Part f b a b x := ⟨m,(w.1.limits m).2.1,.inr rfl⟩
  exact w.1.single _ _ _ _ _ _ _ l (w.2 _ (w.1.span l))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Uniform.unique (w : Uniform d e y f) (p : Uniform d e y g) : f = g := by
  apply w.1.eq_of_inclusion p.1
  intro z l
  obtain ⟨_,_,_,rfl,_,q,_⟩ := w.1.bounded _ l
  obtain ⟨rfl,rfl,rfl⟩ := w.segment l
  exact (p.2 _ ⟨q,.inr rfl⟩).1

def Sealed (t d r e f : Obj A) :=
  ∃ p h, Uniform (zero A) d (formal A) p ∧ Uniform d e (privateName t r) h ∧ Join p h f

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.ends (m : Sealed t d r e f) (n : IsFinite f) : Word (zero A) e f := by
  obtain ⟨_,_,p,q,k⟩ := m
  exact k.word p.1 q.1 n

theorem seal_word (t : Obj A) (h : WordAt b d r e) :
    ∃ f, Sealed t d r e f ∧ Word (zero A) e f := by
  obtain ⟨p,y⟩ := uniform h.left (.inl h.2.1) (formal A)
  obtain ⟨g,u⟩ := uniform h.right (h.2.2.1.chain h.2.2.2.1 h.right) (privateName t r)
  obtain ⟨f,w,v⟩ := join s y.1 u.1
  exact ⟨_,⟨_,_,y,u,v⟩,w⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.front (h : Sealed t d r e f) (l : InPort i d) :
    Part f i (zero A) d (formal A) := by
  obtain ⟨_,_,p,_,j⟩ := h
  exact j.part.mpr (.inl (p.2 i l))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.tail (h : Sealed t d r e f) (l : Span d e i) :
    Part f i d e (privateName t r) := by
  obtain ⟨_,_,_,p,j⟩ := h
  exact j.part.mpr (.inr (p.2 i l))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.read (h : Sealed t d r e f) (w : Word (zero A) e f)
    (l : Span d e i) :
    Read f i m z ↔ m = d ∧ ∃ v out, Clip r d i v ∧ lookup t (triple d v i) out ∧
      z = installed t out := Read.iff_part w (h.tail l)

#print axioms seal_word
#print axioms Sealed.read
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
