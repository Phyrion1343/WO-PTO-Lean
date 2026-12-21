import OneYTruth.WeakTR.PortMatchErase

/-! The two forms of a word of an e-port template in §2.1. -/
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

def AllReal (f : Obj A) := ∀ i z, AtPos f i z → ∃ y, z = Addr y
def AllPrivate (f : Obj A) := ∀ i z, AtPos f i z → ∃ t r, z = privateName t r
def PrivateTail (d f : Obj A) := ∃ b, Word d b f ∧ AllPrivate f

def Front (r f : Obj A) := Word (zero A) r f ∧ AllReal f

def Plain (w : Obj A) :=
  ∃ r f g, mem (zero A) r ∧ Front r f ∧ PrivateTail r g ∧ Join f g w

def Window (e w r f g : Obj A) :=
  mem r e ∧ Front r f ∧ PrivateTail e g ∧ ∃ h, Uniform (zero A) e (formal A) h ∧
    Plug f g h r e w

def TemplateWord (e w : Obj A) := Plain w ∨ ∃ r f g, Window e w r f g

def OpenRoot (e w : Obj A) := ∃ f g, Window e w (zero A) f g

def RootAt (p i : Obj A) := ∀ j, ¬ lookup p i j

/-- Tail marks of a template lie in an ordinal. A common bound is fixed
when the scene containing these finite templates is frozen. -/
def OrdMarks (d l : Obj A) :=
  ∀ i m, mem i d → MarkAt l i m → IsOrd m

def Template (e d p f l : Obj A) :=
  IsOrd e ∧ mem (zero A) e ∧ Frame d p f l ∧
  ∀ i w, lookup f i w → TemplateWord e w ∧ (RootAt p i → OpenRoot e w) ∧ OrdMarks d l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem uniform_letter (p : Uniform a b x f) (q : AtPos f i z) : z = x := by
  obtain ⟨_,_,l⟩ := q
  exact (p.segment l.1).2.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllPrivate.no_addr (p : AllPrivate f) (q : Address f i x) : False := by
  obtain ⟨_,_,h⟩ := p _ _ q
  exact private_ne _ _ _ h.symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plain.no_formal (p : Plain w) (q : AtPos w i (formal A)) : False := by
  obtain ⟨_,_,_,_,a,⟨_,_,b⟩,h⟩ := p
  rcases h.read.mp q with l|l
  · obtain ⟨_,g⟩ := a.2 _ _ l
    exact Outside.ne (.inl rfl) _ g
  obtain ⟨_,_,g⟩ := b _ _ l
  exact private_outer _ _ _ g.symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Window.le (p : Window e w r f g) : Le r e := .inl p.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Window.formal_at (p : Window e w r f g) :
    AtPos w i (formal A) ↔ Span r e i := by
  obtain ⟨a,b,⟨_,_,q⟩,_,h,l⟩ := p
  rw [l.read h.1 (.inr rfl)]
  constructor
  · rintro ((v|⟨v,_⟩)|v)
    · obtain ⟨_,u⟩ := b.2 _ _ v
      exact (Outside.ne (.inl rfl) _ u).elim
    · exact v
    obtain ⟨_,_,u⟩ := q _ _ v
    exact (private_outer _ _ _ u.symm).elim
  intro v
  exact .inl (.inr ⟨v,_,_,h.2 _ (between h.1.finish b.1.order (.inr rfl) v)⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Window.address (p : Window e w r f g) : Address w i y ↔ Address f i y := by
  obtain ⟨_,_,⟨_,_,q⟩,_,h,l⟩ := p
  rw [Address,l.read h.1 (.inr rfl)]
  constructor
  · rintro ((v|⟨_,v⟩)|v)
    · exact v
    · exact (Outside.ne (.inl rfl) _ (uniform_letter h v).symm).elim
    exact (q.no_addr v).elim
  exact fun v => .inl (.inl v)

#print axioms Window.formal_at
#print axioms Window.address
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
