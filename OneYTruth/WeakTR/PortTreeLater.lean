import OneYTruth.WeakTR.PortTreeRules

/-! A new child of a retained node can only be a copy of the split root. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

variable (src : Frame d p₀ f l₀)
include src

theorem Rewrite.later (n : mem i x) (nv : mem v e) (r : Le x v)
    (edge : lookup p₁ v i) :
    lookup p₀ x i ∧ ∃ m a b g h k, MarkAt l₀ x m ∧ AddressMap x d a b g e h ∧
      SiblingEdges p₀ g h p₁ ∧ SiblingData l₀ g x m e l₁ ∧ Image h k x v := by
  have ox := member_ord src.tree.ord rw₀.cut
  rcases rw₀ with ⟨_,_,rfl,_⟩|⟨m,a,b,g,h,ex,_,sm,ed,lab⟩
  · exact (opposite (member_ord ox nv) r nv).elim
  obtain ⟨k,j,l,nj,u⟩ := sm.all s nv
  have old := (image_parent s sm ed src (sm.fixed l n) u).mpr edge
  rcases SetTree.Build.compare _ _ ox (member_ord sm.ord nj) with lt|rfl|lt
  · obtain ⟨_,q,b⟩ := ex.child s src nj lt
    obtain rfl := src.tree.single old q
    exact (opposite (member_ord ox n) b n).elim
  · exact ⟨old,m,a,b,g,h,k,ex.2.1,sm,ed,lab,u⟩
  obtain rfl := sm.single _ u (sm.fixed l lt)
  exact (opposite (member_ord ox lt) r lt).elim

def Stay (x j w : Obj A) := mem j x ∧ j = w

theorem Rewrite.stable (n : mem i x) (ne : ¬lookup p₀ x i) :
    Correspond (Stay x) d p₀ i e p₁ i := by
  have ox := member_ord src.tree.ord rw₀.cut
  have o := rw₀.limit s
  have oe : IsOrd e := by
    rcases rw₀ with ⟨_,_,rfl,_⟩|⟨_,_,_,_,_,_,_,sm,_⟩
    · exact ox
    exact sm.pos.ordinal sm.order
  refine ⟨fun a b => (Defined.arithmetic s (a.mem (.const _ x))).and
    (Defined.arithmetic s (a.eq b)),?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨m,rfl⟩
    exact ⟨src.tree.ord.1 _ rw₀.cut _ m,o.down oe m⟩
  · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    exact Iff.rfl
  · intro j m p
    rcases SetTree.Build.compare _ _ (member_ord src.tree.ord m)
      (member_ord src.tree.ord rw₀.cut) with l|rfl|r
    · exact ⟨_,l,rfl⟩
    · exact (ne p).elim
    rcases rw₀ with ⟨tip,_⟩|⟨_,_,_,_,_,ex,_⟩
    · exact (opposite ox (tip.2 _ m) r).elim
    obtain ⟨_,q,b⟩ := ex.child s src m r
    obtain rfl := src.tree.single p q
    exact (opposite (member_ord ox n) b n).elim
  · intro w m p
    rcases SetTree.Build.compare _ _ (member_ord oe m) (o.ord oe) with l|l|l
    · exact ⟨_,l,rfl⟩
    · exact (ne (rw₀.later s src n m (.inr l.symm) p).1).elim
    exact (ne (rw₀.later s src n m (.inl l) p).1).elim
  rintro _ _ ⟨m,rfl⟩
  exact rw₀.prefix s src m

#print axioms Rewrite.stable

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
