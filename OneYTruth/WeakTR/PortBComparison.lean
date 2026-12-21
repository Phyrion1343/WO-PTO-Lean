import OneYTruth.WeakTR.PortPrimary

/-! The full right-hand word uses the exact suffix of the private name. No equivalence by pointwise values is used for shared segments. -/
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
theorem Sealed.primary (p : Sealed t d r e g)
    (h : Uniform (zero A) e (formal A) f) : Facing (Primary t d r e) f g := by
  obtain ⟨_,_,u,v,j⟩ := p
  intro a b y m
  refine .inr ?_
  intro i q
  rcases (j _).mp m with l|l
  · obtain ⟨rfl,rfl,rfl⟩ := u.segment l
    exact ⟨_,⟨_,_,h.2 _ (between h.1.finish (.inr rfl) v.1.order q)⟩,.inl ⟨rfl,q.2⟩⟩
  obtain ⟨rfl,rfl,rfl⟩ := v.segment l
  exact ⟨_,⟨_,_,h.2 _ (between h.1.finish u.1.order (.inr rfl) q)⟩,.inr ⟨rfl,q⟩⟩

theorem Substitute.compare (m : Sealed t d r e h) (n : IsFinite h)
    (u : Word (zero A) a w) (l : Substitute e w h z) :
    Word (zero A) a z ∧ Facing (Primary t d r e) w z := by
  rcases l with ⟨_,rfl⟩|⟨_,_,_,p,b⟩
  · exact ⟨u,.refl _ _⟩
  obtain ⟨g,_⟩ := p.end_at s u
  obtain ⟨k,v,_,_,t',b'⟩ := p
  have x := m.ends n
  obtain ⟨_,q,a⟩ := plug s v.1 g x (.inl k) (.inr rfl)
  obtain rfl := b.unique a
  exact ⟨q,Facing.plug (.refl _ _) (.refl _ _) (m.primary t') t'.1 x (.inr rfl) b' b⟩

theorem MakeB.compare (p : MakeB t d r e x y) :
    AlignedState (Primary t d r e) x y := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,a,b,m,n,k⟩ := p
  have u := a.2.2.1
  have v := b.2.2.1
  refine ⟨_,_,_,_,_,rfl,rfl,u,v,primary_off _ _ _ _,u.full,v.full,?_⟩
  intro i w z l h
  obtain ⟨_,_,q⟩ := u.words.2 _ _ l
  exact ⟨_,q,(k _ _ _ l h).compare s m n q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MakeB.template (p : MakeB t d r e x y) : IsTemplate d y := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_,h,_⟩ := p
  exact ⟨_,_,_,_,rfl,h⟩

#print axioms MakeB.compare
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
