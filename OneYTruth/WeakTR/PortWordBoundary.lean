import OneYTruth.WeakTR.PortStaticSeven

/-! A cut at an existing segment boundary retains the original partition. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Restrict.contains (t : Restrict w d e z) (h : mem (triple a b x) w)
    (l : Le d a) (m : mem a b) (r : Le b e) : mem (triple a b x) z :=
  t.spec.mpr ⟨_,_,h,⟨.inr rfl,l,.inl rfl⟩,⟨.inr rfl,r,.inl rfl⟩,m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Restrict.whole (t : Word a b w) : Restrict w a b w := by
  intro z
  constructor
  · intro h
    obtain ⟨_,_,_,rfl,l,m,r⟩ := t.bounded _ h
    exact ⟨_,h,_,_,_,_,_,rfl,rfl,⟨.inr rfl,l,.inl rfl⟩,⟨.inr rfl,r,.inl rfl⟩,m⟩
  rintro ⟨_,h,_,_,_,_,_,rfl,rfl,q⟩
  obtain ⟨l,m,r⟩ := t.limits h
  obtain ⟨rfl,rfl⟩ := q.single ⟨⟨.inr rfl,l,.inl rfl⟩,⟨.inr rfl,r,.inl rfl⟩,m⟩ t.finish
  exact h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.emptyLeft (w : Obj A) : Join (zero A) w w :=
  fun _ => (or_iff_right (SetTree.zero _ _)).symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.emptyRight (w : Obj A) : Join w (zero A) w :=
  fun _ => (or_iff_left (SetTree.zero _ _)).symm

theorem Word.at_boundary (t : Word a b w) (l : Le a m) (r : Le m b)
    (br : ∀ i j x, mem (triple i j x) w → Le j m ∨ Le m i) :
    ∃ f g, Word a m f ∧ Word m b g ∧ Restrict w a m f ∧ Restrict w m b g ∧ Join f g w := by
  obtain ⟨f,p,v⟩ := restrict s t (.inr rfl) l r
  obtain ⟨g,q,u⟩ := restrict s t l r (.inr rfl)
  obtain ⟨z,k,y⟩ := join s p q
  suffices w = z by subst z; exact ⟨_,_,p,q,v,u,y⟩
  apply t.eq_of_inclusion k
  intro i h
  obtain ⟨_,_,_,rfl,a,b,c⟩ := t.bounded _ h
  exact (y _).mpr ((br _ _ _ h).imp (Restrict.contains v h a b) (fun l => Restrict.contains u h l b c))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.openRoot (n : WordAt b d r e) (k : Sealed t d r e w) :
    OpenRoot d w := by
  obtain ⟨_,_,a,b,j⟩ := k
  refine ⟨zero A,_,n.2.1,⟨empty_word (member_ord n.left n.2.1),?_⟩,
    ⟨_,b.1,?_⟩,_,a,_,_,Restrict.whole a.1,Join.emptyLeft _,j⟩
  · rintro _ _ ⟨_,_,m,_⟩
    exact (SetTree.zero _ _ m).elim
  intro _ _ p
  exact ⟨_,_,uniform_letter b p⟩

theorem sealed_word (n : WordAt b d r e) (t : Obj A) :
    ∃ w, Word (zero A) e w ∧ Sealed t d r e w := by
  obtain ⟨_,u⟩ := uniform n.left (.inl n.2.1) (formal A)
  obtain ⟨_,v⟩ := uniform n.right (n.2.2.1.chain n.2.2.2.1 n.right) (privateName t r)
  obtain ⟨_,p,q⟩ := join s u.1 v.1
  exact ⟨_,p,_,_,u,v,q⟩

#print axioms sealed_word
#print axioms Word.at_boundary

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
