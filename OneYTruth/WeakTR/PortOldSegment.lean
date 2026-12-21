import OneYTruth.WeakTR.PortBased

/-! Actual old names represented by an archive segment, with a retained real boundary. -/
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


def OldSegment (b w r m k : Obj A) :=
  IsOrd r ∧ Le r b ∧ Le k b ∧ Live w (zero A) r m k

/-- The isolated word is on the left. Only unchanged private segments require
literal segment equality on the right. A frozen old-name segment may
correspond to more than one physical piece. -/
def ReflectPiece (D : Class₂ A) (t b w m k x : Obj A) :=
  (∃ i v, x = Addr i ∧ D i v ∧ ∀ j, Span m k j → Address w j v) ∨
  (∃ a r, x = privateName a r ∧ mem (triple m k x) w) ∨
  (x = formal A ∧ m = zero A ∧ k = tag₁ A ∧ Address w (tag₁ A) (zero A)) ∨
  ∃ r, x = privateName t r ∧ OldSegment b w r m k

def Reflects (D : Class₂ A) (t b f w : Obj A) :=
  ∀ m k x, mem (triple m k x) f → ReflectPiece D t b w m k x

def OffRoot (D : Class₂ A) := ∀ ⦃i v⦄, D i v → v ≠ zero A

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.send (q : Reflects D t b f w) (p : Address f j x) :
    ∃ v, D x v ∧ Address w j v := by
  obtain ⟨_,_,c,l⟩ := p
  rcases q _ _ _ c with ⟨_,_,eq,v,k⟩|⟨_,_,eq,_⟩|⟨eq,_⟩|⟨_,eq,_⟩
  · obtain rfl := (pair_split eq).2
    exact ⟨_,v,k _ l⟩
  · exact (private_ne _ _ _ eq.symm).elim
  · exact (Outside.ne (.inl rfl) _ eq.symm).elim
  exact (private_ne _ _ _ eq.symm).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.receive (q : Reflects D t b f w) (p : Word (zero A) d f)
    (u : Word (zero A) d w) (v : Address w j x) (ne : x ≠ zero A) :
    ∃ i, Address f j i ∧ D i x := by
  obtain ⟨_,_,h⟩ := v
  obtain ⟨m,k,y,a⟩ := p.reads _ (u.span h)
  rcases q _ _ _ a.1 with ⟨i,z,rfl,g,l⟩|⟨_,_,rfl,c⟩|⟨_,rfl,rfl,c⟩|⟨_,_,_,_,_,l⟩
  · obtain rfl := Address.unique u (l _ a.2) ⟨_,_,h⟩
    exact ⟨_,⟨_,_,a⟩,g⟩
  · exact (private_ne _ _ _ (u.unique ⟨_,_,c,a.2⟩ ⟨_,_,h⟩)).elim
  · obtain rfl := (first_le (Le.ord (u.span h).2 p.finish) a.2.1).same a.2.2 (Le.ord (u.span h).2 p.finish)
    exact (ne (Address.unique u ⟨_,_,h⟩ c)).elim
  rcases (l.2.1 _ a.2 _).mp ⟨_,_,h⟩ with ⟨_,e⟩|⟨_,e⟩
  · exact (ne (pair_split e).2).elim
  exact (Outside.ne (.inr (.inl rfl)) _ e.symm).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.focus (q : Reflects D t b f w) (p : Word (zero A) d f)
    (u : Word (zero A) d w) (v : Address w j (zero A))
    (off : OffRoot D) (ne : j ≠ tag₁ A) :
    ∃ m k r, Part f j m k (privateName t r) ∧ OldSegment b w r m k := by
  obtain ⟨_,_,h⟩ := v
  obtain ⟨m,k,y,a⟩ := p.reads _ (u.span h)
  rcases q _ _ _ a.1 with ⟨_,_,_,g,l⟩|⟨_,_,rfl,c⟩|⟨_,rfl,rfl,_⟩|⟨_,rfl,l⟩
  · exact (off g (Address.unique u (l _ a.2) ⟨_,_,h⟩)).elim
  · exact (private_ne _ _ _ (u.unique ⟨_,_,c,a.2⟩ ⟨_,_,h⟩)).elim
  · exact (ne (Le.same a.2.2 (first_le (Le.ord (u.span h).2 p.finish) a.2.1)
      (Le.ord (p.limits a.1).2.2 p.finish))).elim
  exact ⟨_,_,_,a,l⟩

#print axioms Reflects.receive
#print axioms Reflects.focus

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
