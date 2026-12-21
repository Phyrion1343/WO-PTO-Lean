import OneYTruth.WeakTR.PortCarry

/-! Point conditions are preserved at every copied or retained position. -/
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

variable (data₀ : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
    (z₀' : Exact (ValueAt f g h t x u) e f') (z₁' : Labels l₀ g e l₁)
include data₀ r₀ z₀' z₁'

variable (o₀ : Preorder K d) (ancestry : Ancestral K f)
    (labels : Single (lookup l₀)) (boss : Ordinary l₀ x)
include o₀ ancestry labels boss

omit labels boss o₀ ancestry z₁' in
theorem Input.copy_owned (v₀ : lookup g (pair k i) v) (w₀ : lookup g (pair k y) w)
    (n : i ≠ x) (p : Owned f i y c) : Owned f' v w c := by
  obtain ⟨l,m,_⟩ := r₀.coordinates v₀
  have q := (data₀.actual s r₀ z₀').repeated s
  exact (q.same _ l _ _ m n (r₀.origin s v₀)).owned
    (r₀.single _) p (r₀.origin s w₀)

theorem Input.retains_chip (v₀ : lookup g (pair k i) v) (p : Packet K f l₀ i) :
    Packet (Bottom K g x u) f' l₁ v := by
  obtain ⟨y,c,q,⟨a,_,b,l⟩,m,n⟩ := p
  obtain ⟨w,w₀,t⟩ := data₀.carry_chip s r₀ z₁' o₀ ancestry labels boss v₀ q
  exact ⟨_,_,t,⟨a,_,(data₀.size_image s r₀ z₀' (r₀.origin s w₀)).mpr b,l⟩,
    (data₀.size_image s r₀ z₀' (r₀.origin s v₀)).mpr m,
    data₀.copy_owned s r₀ z₀' v₀ w₀ (boss.off_chip labels q.chip) n⟩

theorem Input.retains_exit (v₀ : lookup g (pair k i) v) (p : Exit K d f l₀ i) :
    Exit (Bottom K g x u) e f' l₁ v := by
  obtain ⟨n,t,p,m,y,q,c⟩ := p
  obtain ⟨w,w₀,t'⟩ := data₀.carry_exit s r₀ z₁' o₀ ancestry labels boss v₀ n q
  have l := r₀.origin s v₀
  exact ⟨(kind_image s r₀ z₁' l).mpr n,(mark_image s r₀ z₁' l).mpr t,
    copied_leaf r₀ v₀ p o₀.ord (data₀.prior _ _ _ data₀.pay).1,
    (data₀.size_image s r₀ z₀' l).mpr m,_,t',
    data₀.copy_owned s r₀ z₀' v₀ w₀ (boss.off_exit labels n) c⟩

theorem Input.retains (v₀ : lookup g (pair k i) v) (p : Point K d f l₀ i) :
    Point (Bottom K g x u) e f' l₁ v := by
  have l := r₀.origin s v₀
  rcases p with ⟨a,c,b,w⟩|⟨a,c,b,w⟩|p|p
  · exact .inl ⟨(kind_image s r₀ z₁' l).mpr a,_,(data₀.size_image s r₀ z₀' l).mpr b,w⟩
  · exact .inr (.inl ⟨(kind_image s r₀ z₁' l).mpr a,_,(data₀.size_image s r₀ z₀' l).mpr b,w⟩)
  · exact .inr (.inr (.inl (data₀.retains_chip s r₀ z₀' z₁' o₀ ancestry labels boss v₀ p)))
  exact .inr (.inr (.inr (data₀.retains_exit s r₀ z₀' z₁' o₀ ancestry labels boss v₀ p)))

#print axioms Input.retains
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
