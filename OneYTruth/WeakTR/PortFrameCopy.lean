import OneYTruth.WeakTR.PortFrame

/-! Admissibility for every list, before and after removal of its first seam. -/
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

variable (o₀ : Frame d p₀ f l₀) (z₂' : Edges p₀ g x u p₁)
include o₀ z₂'

theorem Input.frame : Frame e p₁ f' l₁ := by
  have n := (data₀.prior _ _ _ data₀.pay).1
  have q := o₀.data.restrict o₀.tree.ord n
  have boss := o₀.targets.target data₀.pay
  constructor
  · exact r₀.size
  · apply Exact.entries (K:=Bottom (lookup p₀) g x u)
    intro z
    rw [show mem z p₁ ↔ _ from z₂' z]
    constructor
    · rintro ⟨i,v,rfl,m⟩
      exact ⟨_,_,rfl,(endpoints r₀ _ _ m).1,m⟩
    rintro ⟨_,_,rfl,_,m⟩
    exact ⟨_,_,rfl,m⟩
  · rw [Encodes.eq z₂']
    exact (data₀.ordinary s r₀ z₀' o₀.tree o₀.path).1
  · exact z₀'.total (data₀.onDomain s r₀)
  · exact Exact.total z₁' (dataMap r₀ q)
  · exact data₀.hasWords s r₀ z₀'
  · exact data₀.earlier s r₀ z₀'
  · exact data₀.preserves s r₀ z₀'
  · rw [Encodes.eq z₂']
    exact data₀.ancestral s r₀ z₀' o₀.tree o₀.path
  · exact data₀.targets s r₀ z₀' z₁' o₀.targets
  intro v m
  rw [Encodes.eq z₂']
  obtain ⟨_,k⟩ := (r₀.pos.onto _).mp m
  obtain ⟨_,_,rfl,_,t,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain k)
  exact data₀.retains s r₀ z₀' z₁' o₀.tree o₀.path o₀.data.single boss k
    (o₀.points _ (o₀.tree.ord.1 _ n _ t))

omit data₀ r₀ z₀' z₁' z₂' in
theorem Frame.result (v : Link f j u x) (z : Result p₀ f l₀ u x j t y) :
    ∃ e p' f' l', y = Diagram e p' f' l' ∧ Frame e p' f' l' ∧ Preserved p₀ f l₀ u p' f' l' := by
  obtain ⟨_,_,_,_,_,q,r,_,_,_,rfl,p,w,l⟩ := z
  have b := (packed_iff s).mp r
  exact ⟨_,_,_,_,rfl,(o₀.input v q).frame s b w l o₀ p,
    preserved s b o₀.tree (o₀.prior _ _ _ v).1 p w l⟩

#print axioms Frame.result
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
