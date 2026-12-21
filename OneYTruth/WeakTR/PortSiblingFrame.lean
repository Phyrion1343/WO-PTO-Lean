import OneYTruth.WeakTR.PortLowerMarks

/-! Structural preservation under an arbitrary positive split of the last marked subtree. -/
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

variable (frm : Frame d p₀ f l₀) (tail₀ : Exposed d p₀ l₀ x m)
    (r₀ : AddressMap x d a b g e h)
include frm tail₀ r₀

variable (wd : SiblingWords f g h e f') (marks : SiblingData l₀ g x m e l₁)
    (edges₀ : SiblingEdges p₀ g h p₁)
include wd marks edges₀

theorem sibling_tables : Tables e p₁ f' l₁ := by
  have t := Exact.total wd (sibling_maps s frm r₀)
  refine ⟨r₀.size,?_,?_,t,marks.1,fun _ _ _ p q => t.single p q,?_⟩
  · intro z
    rw [show mem z p₁ ↔ _ from edges₀ z,Encodes.eq edges₀]
    constructor
    · rintro ⟨i,j,rfl,q⟩
      obtain ⟨_,_,_,l,h,y⟩ := q
      exact ⟨_,_,rfl,(r₀.pos.onto _).mpr ⟨_,l⟩,_,_,_,l,h,y⟩
    rintro ⟨_,_,rfl,_,q⟩
    exact ⟨_,_,rfl,q⟩
  · rw [Encodes.eq edges₀]
    exact sibling_order s frm tail₀ r₀
  intro v w p
  obtain ⟨l,_,_,_,q,r,h⟩ := (Exact.get wd).mp p
  obtain ⟨_,_,m⟩ := frm.words.2 _ _ r
  obtain ⟨_,_,u,b⟩ := wd.change s frm r₀ (r₀.origin s q) r m
  obtain rfl := moved_unique b h
  exact ⟨l,_,u⟩

theorem sibling_replica (v₀ : Le k a) : Replica (Image h k) d p₀ f l₀ e p₁ f' l₁ := by
  have t := sibling_tables s frm tail₀ r₀ wd marks edges₀
  refine ⟨image_low s h k,r₀.single _,fun p => ⟨((r₀.eq _ _ _).mp p).2.1,r₀.bound s p⟩,
    ?_,?_,?_,?_,?_⟩
  · intro i v j l u
    obtain ⟨_,q⟩ := r₀.full v₀ (r₀.ord.1 _ ((r₀.eq _ _ _).mp l).2.1 _ u)
    exact ⟨_,q,r₀.increasing s q l u⟩
  · intro i v j l u
    obtain ⟨_,q⟩ := r₀.full v₀ (frm.tree.inside _ _ ((r₀.eq _ _ _).mp l).2.1 u)
    rw [Encodes.eq edges₀]
    exact ⟨_,q,(sibling_iff s frm r₀ l).mpr ⟨_,u,q⟩⟩
  · rintro i v k l ⟨_,q⟩
    rcases marks.at_tile s r₀ l frm.data.single q with ⟨_,b⟩|⟨_,_,_,b⟩ <;> exact ⟨_,b⟩
  · rintro i v c l ⟨_,p,q⟩
    obtain ⟨_,p',q',_⟩ := wd.change s frm r₀ l p q
    exact ⟨_,p',q'⟩
  intro i v j w l
  obtain ⟨_,p⟩ := frm.word ((r₀.eq _ _ _).mp l).2.1
  obtain ⟨_,_,q⟩ := frm.words.2 _ _ p
  obtain ⟨_,p',_,q'⟩ := wd.change s frm r₀ l p q
  exact Copied.mirror ⟨_,_,p,p',q'⟩ frm.words t.words j w

#print axioms sibling_replica
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
