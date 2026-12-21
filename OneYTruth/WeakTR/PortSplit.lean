import OneYTruth.WeakTR.PortSiblingFrame

/-! The exposed root cannot be an exit. The mark bound is inherited in every copy. -/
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

omit wd [Nonempty R] in
theorem sibling_exit (p : Image h k i v) : SafeExit d p₀ f l₀ e p₁ l₁ i v := by
  intro h
  have ix : i ≠ x := by
    rintro rfl
    have eq := tail₀.2.1.unique frm.data.single h.2.1
    exact SetTree.irrefl _ (eq ▸ tail₀.2.2.1)
  obtain ⟨_,t⟩ := h.2.1
  obtain ⟨_,y⟩ := (marks.at_tile s r₀ p frm.data.single t).resolve_right (fun q => ix q.1)
  refine ⟨⟨_,y⟩,?_⟩
  intro z l q
  rw [Encodes.eq edges₀] at q
  obtain ⟨_,_,_,a,b,c⟩ := q
  obtain rfl := r₀.origin_eq s p c
  exact h.2.2.1 _ (r₀.coordinates a).2.1 b

theorem sibling_frame : Frame e p₁ f' l₁ := by
  refine cover_frame s frm (sibling_tables s frm tail₀ r₀ wd marks edges₀) ?_
  intro v m
  obtain ⟨_,_,n,_,q⟩ := r₀.all s m
  exact ⟨_,_,sibling_replica s frm tail₀ r₀ wd marks edges₀ n,q,
    sibling_exit s frm tail₀ r₀ marks edges₀ q⟩

omit wd edges₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem sibling_marks (l : MarkedBy d l₀ c) : MarkedBy e l₁ c := by
  refine ⟨l.1,l.2.1,?_⟩
  rintro i n _ ⟨_,p⟩
  obtain ⟨_,_,_,_,q,t,⟨_,a⟩|⟨rfl,_,z,a⟩⟩ := marks.2 _ _ p
  · obtain ⟨rfl,rfl⟩ := pair_split a
    exact l.2.2 _ _ (r₀.coordinates q).2.1 ⟨_,t⟩
  obtain ⟨rfl,rfl⟩ := pair_split a
  exact l.1.1 _ (l.2.2 _ _ (tail₀.inside frm) tail₀.2.1) _ z

#print axioms sibling_frame
#print axioms sibling_marks
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
