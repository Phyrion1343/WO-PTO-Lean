import OneYTruth.WeakTR.PortBottomBridge

/-! All real addresses after equation (2) are strict bottom ancestors. No conclusion from a numerical comparison alone is used. -/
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

def Ancestral (K : Class₂ A) (f : Obj A) := ∀ v w i, Link f i v w → Trace K v w

variable (p₀' : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
include p₀' r₀

variable (z₀ : Exact (ValueAt f g h t x u) e f')
include z₀

variable (b₀' : Preorder K d) (l₀' : Ancestral K f)
include b₀' l₀'

theorem Input.ancestral : Ancestral (Bottom K g x u) f' := by
  have u₀ := (p₀'.prior _ _ _ p₀'.pay).1
  have q₀ := l₀' _ _ _ p₀'.pay
  have b := bottom_copies s b₀' r₀ u₀ q₀
  have z := (p₀'.actual s r₀ z₀).repeated s
  intro v w i l
  obtain ⟨k,y,n,m,h⟩ := z.all _ _ _ l
  by_cases e : y = x
  · subst y
    have fix (h₀ : Link f i x w) : Trace (Bottom K g x u) v w :=
      b.path s n m (l₀' _ _ _ h₀) h (r₀.fixed n (p₀'.prior _ _ _ h₀).2)
    rcases z.first _ n _ h with g|⟨k',m',q,_,t⟩
    · exact fix ((g _ _).mp l)
    rcases (t _ _).mp l with ⟨_,z',g,t⟩|⟨_,g⟩
    · obtain ⟨y',v',p,r,_,c,w₀⟩ := bottom_parent s b₀' r₀ u₀ q₀ n q h
      have path := l₀' _ _ _ g
      have y₀ := (p₀'.prior _ _ _ g).2
      have path' := path.tail s b₀'.inside u₀ b₀'.low b₀'.single p
        (fun e => SetTree.irrefl _ (e ▸ y₀))
      exact b.chain s (.inl (n.down r₀.count q.1)) r path' c t w₀
    exact fix g
  obtain ⟨_,p,t⟩ := (z.same _ n _ _ m e h _ _).mp l
  exact b.path s n m (l₀' _ _ _ p) h t

theorem Input.ordinary : Preorder (Bottom K g x u) e ∧
    ∀ v w i, Link f' i v w → Under (Bottom K g x u) v w := by
  have h := p₀'.ancestral s r₀ z₀ b₀' l₀'
  have y := p₀'.earlier s r₀ z₀
  exact ⟨bottom_order s b₀' r₀ (p₀'.prior _ _ _ p₀'.pay).1 (l₀' _ _ _ p₀'.pay),
    fun _ _ _ p => ⟨h _ _ _ p,(y _ _ _ p).2⟩⟩

#print axioms Input.ordinary
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
