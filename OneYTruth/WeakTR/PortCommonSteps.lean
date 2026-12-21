import OneYTruth.WeakTR.PortCommonHeat

/-! Visible actions in the simple game do not create a different direct word. -/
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


def Common (w y : Obj A) := ∃ d p f l, y = Diagram d p f l ∧ CommonRoot f w

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Common.at_diagram : Common w (Diagram d p₀ f l₀) ↔ CommonRoot f w := by
  constructor
  · rintro ⟨_,_,_,_,h,q⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj h
    exact q
  exact fun q => ⟨_,_,_,_,rfl,q⟩

variable (base₀ : CommonRoot f w) (nr : NoReal w) (frm : Frame d p₀ f l₀)
include base₀ nr frm

theorem Divide.common (r : Divide d p₀ f l₀ x m a z) : Common w z := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,k,_,p,_⟩ := r
  have q := (packed_iff s).mp k
  apply Common.at_diagram.mpr
  intro i z t
  obtain ⟨_,_,_,_,g,l,c⟩ := (Exact.get p).mp t
  obtain ⟨n,b,_⟩ := q.coordinates g
  exact copied_common base₀ nr frm q n b l c

theorem BareMove.common {o : Obj A} (r : BareMove o d p₀ f l₀ u z) : Common w z := by
  rcases r with ⟨_,_,_,rfl,_,p,_⟩|⟨_,_,_,_,_,l,_,_,_,v⟩|⟨_,_,h⟩|⟨_,_,_,_,_,_,rfl,_,p,_⟩
  · exact Common.at_diagram.mpr fun _ _ m => base₀ _ _ (p.get.mp m).2
  · obtain ⟨_,_,_,_,_,cuts,m,_,_,_,rfl,_,b,_⟩ := v
    have a := (packed_iff s).mp m
    apply Common.at_diagram.mpr
    intro i z t
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact Column.common s base₀ nr a (frm.input l cuts) frm n k y
  · obtain ⟨fire,_,_,_,_,_,_,_,_,_,rfl,m,_,b,_⟩ := h
    have a := (packed_iff s).mp m
    apply Common.at_diagram.mpr
    intro i z t
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact HotColumn.common s base₀ nr frm fire a n k y
  exact Common.at_diagram.mpr fun _ _ m => base₀ _ _ (p.get.mp m).2

omit nr in
theorem Act.common {o : Obj A} (awake : o ≠ tag₀ A) (r : Act J o a p₀ f l₀ u z) :
    Common w z := by
  obtain ⟨v,_,_,_,_,x,_,j,l,_,_,_,_,_,_,_,_,_,_,_,q,t,h,rfl,_,_,y⟩ := r
  obtain ⟨_,_,link⟩ := v.resolve_left awake
  obtain rfl := frm.full.single h x
  obtain ⟨_,_,b⟩ := frm.words.2 _ _ h
  have lim := Le.down (l.position b).2 b.finish l.bound
  apply Common.at_diagram.mpr
  intro i z p
  rcases ((Exact.get y).mp p).2 with ⟨_,k⟩|⟨_,_,_,k,u⟩
  · exact base₀ _ _ k
  obtain ⟨_,_,m⟩ := q.2.2.1.words.2 _ _ k
  exact .inr (u.realFirst (graft_defined q (scale_iff.mp t) k) m b (.inl lim)
    (frm.realFirst s h link))

#print axioms Act.common
#print axioms BareMove.common

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
