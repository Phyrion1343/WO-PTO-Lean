import OneYTruth.WeakTR.PortAttach

/-! Equation (7) at the level of whole coded positions. -/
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

structure Installed (p f l u m y z : Obj A) : Prop where
  state : ∃ e p' f' l' d q w t, ∃ D : Class₂ A,
    y = Diagram e p' f' l' ∧ z = Diagram d q w t ∧
    Preserved p f l u p' f' l' ∧ Suffix D u d e ∧
    Attached D (lookup p) (lookup p') (lookup q) u ∧
    (∀ i j r, D i j → (lookup t i r ↔ lookup l' j r)) ∧
    (∀ i j r v, D i j → i ≠ zero A → lookup w i r → lookup f' j v → Transport Eq D r v) ∧
    (∀ j r b v a, D (zero A) j → lookup w (zero A) r → Word (zero A) b r →
      lookup f u a → lookup f' j v → Splice a r m b v)

theorem Issued.installed (p : Input f d (zero A) u j a t)
    (o : Preorder (lookup p₀) d) (r : Rooted (lookup p₀) d)
    (v : Issued K (Result p₀ f t₀ u (zero A) j) f u (zero A) j t₂ y m t₃ z) :
    Installed p₀ f t₀ u m y z := by
  obtain ⟨n,n',l,w,_,c,_,k,h,l',w',_⟩ := v
  obtain ⟨_,g,_,_,a₀,_,_,_,rfl,b₀,f₀,x₀⟩ := Result.unpack s l w
  obtain ⟨_,g',_,_,a₁,_,_,_,rfl,b₁,f₁,x₁⟩ := Result.unpack s l' w'
  have r₀ := Rehang.mk a₀ a₁ k
  have q := p.other l
  have q' := p.other l'
  have n₀ := (p.prior _ _ _ p.pay).1
  refine ⟨_,_,_,_,_,_,_,_,Hang g g',rfl,rfl,preserved s a₀ o n₀ b₀ f₀ x₀,r₀.is_suffix s,?_,
    fun _ _ _ h => r₀.labels x₀ x₁ h,?_,?_⟩
  · rw [Encodes.eq b₀,Encodes.eq b₁]
    exact r₀.attached s q o r
  · intro i j w v l y t z
    exact r₀.words s q q' f₀ f₁ h l y z t
  intro j r b v a t m₀ u₀ h' k'
  have l₀ := (preserved s a₁ o n₀ b₁ f₁ x₁).word (v:=r) a₁.first
  exact r₀.first_word s q f₀ t c k' (l₀.mp m₀) h' u₀

#print axioms Issued.installed
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
