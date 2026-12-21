import OneYTruth.WeakTR.PortWordBoundary

/-! The nonempty real front ends at an actual segment boundary, including at limit positions. -/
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


def EndsAt (w m : Obj A) :=
  ∃ i y, mem (triple m i y) w ∧ ∀ x, y ≠ Addr x

theorem endsAt_low (w₀ : Shown B Γ p) (m₀ : Shown B Γ q) :
    Defined B Γ (fun τ => EndsAt (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s (((m₀.comp ((m1.trans m2).ground B)).pair ((h1.comp (m2.ground B)).pair h2)).mem (w₀.comp ((m1.trans m2).ground B))))
      (by
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact ((Defined.arithmetic s ((h2.comp (m3.ground B)).eq ((Expr.const _ (tag₀ A)).pair h3)))).neg)))


theorem front_end (p : Word (zero A) b w) (real : RealFirst w) (ini : Initial w) :
    ∃ m, mem (zero A) m ∧ Le m b ∧ ∀ i y, AtPos w i y → ((∃ x, y = Addr x) ↔ Le i m) := by
  by_cases h : ∃ m, IsOrd m ∧ EndsAt w m
  · obtain ⟨m,o,⟨j,y,v,no⟩,min₀⟩ := Wide.minimal s (P:=EndsAt w)
      (fun a => endsAt_low s (.const _ _) a) h
    have l := p.limits v
    have r := l.2.2.down p.finish l.2.1
    have bound (i x) (u : Address w i x) : Le i m := by
      have n := ini.bound p ⟨_,_,v,l.2.1,.inr rfl⟩ no
        (l.1.up (l.2.2.ord p.finish) l.2.1) _ _ u
      rcases SetTree.Build.compare _ _ (member_ord (l.2.2.ord p.finish) n) o with c|c|c
      · exact .inl c
      · exact .inr c
      exact (no _ (p.unique ⟨_,_,v,c,.inl n⟩ u)).elim
    obtain ⟨_,u⟩ := real
    refine ⟨m,(bound _ _ u).down o (z_one A),.inl r,?_⟩
    rintro i x ⟨a,c,k,q⟩
    constructor
    · rintro ⟨_,rfl⟩
      exact bound _ _ ⟨_,_,k,q⟩
    intro t
    exact Classical.byContradiction fun ne => min₀ a (t.down o q.1)
      ⟨_,_,k,fun _ e => ne ⟨_,e⟩⟩
  obtain ⟨_,_,_,g⟩ := real
  refine ⟨b,(p.span g).2.down p.finish (z_one A),.inr rfl,?_⟩
  rintro i x ⟨a,c,k,q⟩
  have t := (p.limits k).2
  exact ⟨fun _ => (p.span ⟨k,q⟩).2,fun _ => Classical.byContradiction fun ne =>
    h ⟨_,member_ord (t.2.ord p.finish) t.1,_,_,k,fun _ e => ne ⟨_,e⟩⟩⟩

def ClosedAlphabet (w : Obj A) :=
  ∀ i y, AtPos w i y → (∃ x, y = Addr x) ∨ ∃ t r, y = privateName t r

theorem plain_of_alphabet (p : Word (zero A) b w) (real : RealFirst w) (ini : Initial w)
    (alphabet : ClosedAlphabet w) : Plain w := by
  obtain ⟨m,lt,l,eq⟩ := front_end s p real ini
  have o := l.ord p.finish
  have br : ∀ i j x, mem (triple i j x) w → Le j m ∨ Le m i := by
    intro i j x v
    have k := p.limits v
    rcases SetTree.Build.compare _ _ (member_ord (k.2.2.ord p.finish) k.2.1) o with z|z|z
    · rcases SetTree.Build.compare _ _ (k.2.2.ord p.finish) o with h|h|h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      exact .inl ((eq _ _ ⟨_,_,v,k.2.1,.inr rfl⟩).mp
        ((eq _ _ ⟨_,_,v,z,.inl h⟩).mpr (.inr rfl)))
    · exact .inr (.inr z.symm)
    exact .inr (.inl z)
  obtain ⟨_,_,u,v,k,h,j⟩ := Word.at_boundary s p (.inl lt) l br
  refine ⟨_,_,_,lt,⟨u,?_⟩,⟨_,v,?_⟩,j⟩
  · intro i y a
    obtain ⟨m,t⟩ := (k.at_pos p o).mp a
    exact (eq _ _ t).mpr m.2
  intro i y a
  obtain ⟨m,t⟩ := (h.at_pos p p.finish).mp a
  exact (alphabet _ _ t).resolve_left (fun l => opposite o ((eq _ _ t).mp l) m.1)

#print axioms plain_of_alphabet

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
