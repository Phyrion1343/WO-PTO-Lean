import OneYTruth.WeakTR.PortAlignedCopies

/-! §3.1. The test on a right-hand hot successor transfers to the corresponding left one. -/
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

variable (cmp₀ : Aligned L d f f') (frm : Frame d p₀ f' l₀)
include cmp₀ frm

variable (fire : Firing d p₀ f' l₀ u x c) (r₀ : AddressMap x u a b g e h)
    (hot₀ : HotWords f l₀ c g h x e W₀) (hot₁ : HotWords f' l₀ c g h x e W₁)
include fire r₀ hot₀ hot₁

theorem Aligned.hot_tables : Aligned L e W₀ W₁ := by
  have left := cmp₀.frame frm
  have lfire := cmp₀.firing fire
  refine ⟨cmp₀.off,Exact.total hot₀ (lfire.maps s left r₀),
    Exact.total hot₁ (fire.maps s frm r₀),?_⟩
  intro v w w' p q
  obtain ⟨_,k,i,r,z⟩ := (Exact.get hot₁).mp q
  obtain ⟨n,l,_⟩ := r₀.coordinates r
  have t := (hot₀.get r₀ r).mp p
  rcases t with ⟨e,t⟩|⟨b,t⟩ <;> rcases z with ⟨e',z⟩|⟨b',z⟩
  · exact cmp₀.pair t z
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases t with ⟨m,t⟩|⟨m,_,u,t⟩ <;> rcases z with ⟨y,r⟩|⟨y,_,u',r⟩
  · obtain rfl := t.unique s r₀ n r
    obtain ⟨_,_,o⟩ := (hot₁.words s frm fire r₀).2 _ _ q
    exact ⟨_,o,o,.refl _ _⟩
  · exact (y m).elim
  · exact (m y).elim
  rcases t with ⟨p,t⟩|⟨p,t⟩ <;> rcases r with ⟨q,r⟩|⟨q,r⟩
  · exact cmp₀.heat_length s frm r₀ fire n l u u' q r t
  · exact (q (cmp₀.warm.mp p)).elim
  · exact (p (cmp₀.warm.mpr q)).elim
  exact cmp₀.copied s frm r₀ n l u u' t r

def AlignedState (L : Class₂ A) (y z : Obj A) :=
  ∃ e p f f' l, y = Diagram e p f l ∧ z = Diagram e p f' l ∧
    Frame e p f l ∧ Frame e p f' l ∧ Aligned L e f f'

omit fire r₀ hot₀ hot₁ in
theorem Aligned.heat (q : HeatStep d p₀ f' l₀ u x c z) (r : Framed z) :
    ∃ y, HeatStep d p₀ f l₀ u x c y ∧ AlignedState L y z := by
  obtain ⟨v,a,n,_,_,_,_,_,_,_,rfl,b,p,w,l⟩ := q
  obtain ⟨_,_,_,_,eq,o⟩ := r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have t := (packed_iff s).mp b
  have k := cmp₀.firing v
  obtain ⟨_,h⟩ := k.graph s (cmp₀.frame frm) t
  have comp := cmp₀.hot_tables s frm v t h w
  exact ⟨_,⟨k,_,n,_,_,_,_,_,_,_,rfl,b,p,h,l⟩,_,_,_,_,_,rfl,rfl,comp.frame o,o,comp⟩

#print axioms Aligned.heat
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
