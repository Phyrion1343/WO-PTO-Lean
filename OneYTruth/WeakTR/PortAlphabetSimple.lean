import OneYTruth.WeakTR.PortRealBoundary

/-! The simple game's alphabet, with the head symbol confined to the first position. -/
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


def SimpleLetters (w : Obj A) :=
  ∀ i y, AtPos w i y → (∃ x, y = Addr x) ∨ (∃ t r, y = privateName t r) ∨
    y = star A ∨ i = tag₁ A ∧ y = head A

def SimpleWords (f : Obj A) := ∀ i w, lookup f i w → SimpleLetters w

def SimpleState (z : Obj A) := ∃ d p f l, z = Diagram d p f l ∧ SimpleWords f

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SimpleState.at_diagram : SimpleState (Diagram d p₀ f l₀) ↔ SimpleWords f := by
  constructor
  · rintro ⟨_,_,_,_,eq,q⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
    exact q
  exact fun q => ⟨_,_,_,_,rfl,q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SimpleLetters.move (p : SimpleLetters w) (k : Transport D K w z)
    (u : Single D) (v : Stays D w) : SimpleLetters z := by
  rintro i x ⟨_,_,q,l⟩
  obtain ⟨_,_,_,q,h,g,c⟩ := k.spec.mp q
  rcases c with ⟨_,_,_,b,_⟩|⟨b,rfl⟩
  · exact .inl ⟨_,b⟩
  obtain ⟨j,y⟩ := v _ _ _ q b
  obtain rfl := u h j
  obtain rfl := u g y
  exact p _ _ ⟨_,_,q,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SimpleLetters.copy (p : SimpleLetters w) (k : Transport Eq K w z) :
    SimpleLetters z := p.move k (fun _ _ _ p q => p.symm.trans q) (fun _ _ _ _ _ => ⟨rfl,rfl⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SimpleLetters.splice (p : SimpleLetters w) (q : SimpleLetters z)
    (v : Word (zero A) c w) (u : Word (zero A) d z) (k : Le m c)
    (r : Splice w z m d h) : SimpleLetters h := by
  intro i x t
  rcases (r.read v u k).mp t with l|l
  · exact p _ _ l.2
  exact q _ _ l.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllReal.simple (p : AllReal f) : SimpleLetters f :=
  fun _ _ t => .inl (p _ _ t)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllPrivate.simple (p : AllPrivate f) : SimpleLetters f :=
  fun _ _ t => .inr (.inl (p _ _ t))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plain.simple (p : Plain w) : SimpleLetters w := by
  obtain ⟨_,_,_,_,u,⟨_,_,k⟩,t⟩ := p
  intro i x z
  rcases t.read.mp z with j|j
  · exact u.2.simple _ _ j
  exact k.simple _ _ j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bind.simple (k : SimpleLetters h) (u : Word (zero A) b h) (l : Le e b)
    (r : Bind D e w h f) : SimpleLetters f := by
  rcases r with ⟨p,t⟩|⟨_,_,_,_,⟨_,v,⟨_,_,g⟩,_⟩,t,q⟩
  · exact p.simple.copy t
  intro i x a
  rcases (q.read u l).mp a with (z|z)|z
  · exact (v.2.simple.copy t) _ _ z
  · exact k _ _ z.2
  exact g.simple _ _ z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Locked.simple (p : Locked b w) : SimpleLetters w := by
  rintro i x ⟨_,_,h⟩
  have z := p.1.span h
  refine .inr (.inr ?_)
  rcases first_le (z.2.ord p.1.finish) z.1 with l|l
  · exact .inl (p.1.unique ⟨_,_,h⟩ (p.2.2 _ ⟨l,z.2⟩))
  subst i
  exact .inr ⟨rfl,p.1.unique ⟨_,_,h⟩ p.2.1⟩

#print axioms Bind.simple

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
