import OneYTruth.WeakTR.PortEraseBuild

/-! Every split makes siblings, with the old parent outside the common final subtree. -/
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

def Sibling (p g h v w : Obj A) :=
  ∃ k i y, lookup g (pair k i) v ∧ lookup p i y ∧ Image h k y w

omit frm tail₀ [Nonempty R] in
theorem AddressMap.canonical (p : Image h k i v) :
    ∃ l, lookup g (pair l i) v ∧ (l = k ∨ mem i x) := by
  obtain ⟨_,n,⟨m,rfl⟩|⟨_,q⟩⟩ := (r₀.eq _ _ _).mp p
  · exact ⟨_,r₀.initial s n,.inr m⟩
  exact ⟨_,q,.inl rfl⟩

omit frm tail₀ [Nonempty R] in
theorem AddressMap.origin_eq (p : Image h k i v) (q : Image h k' j v) : i = j := by
  obtain ⟨_,l,_⟩ := r₀.canonical s p
  obtain ⟨_,t,_⟩ := r₀.canonical s q
  exact (pair_split (r₀.pos.injective r₀.order l t)).2

omit frm tail₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.to_left (p : Image h k i v) (l : mem j i)
    (q : Image h k j w) (n : mem i x) (r : Le k' a) : Image h k' j w := by
  have m := (member_ord r₀.ord r₀.first).1 _ n _ l
  obtain rfl := r₀.single _ q (r₀.fixed (r₀.eq _ _ _ |>.mp p).1 m)
  exact r₀.fixed r m

omit tail₀ [Nonempty R] in
theorem sibling_iff (p : Image h k i v) :
    Sibling p₀ g h v w ↔ ∃ y, lookup p₀ i y ∧ Image h k y w := by
  obtain ⟨l,t,r⟩ := r₀.canonical s p
  obtain ⟨q,m,_⟩ := (r₀.eq _ _ _).mp p
  constructor
  · rintro ⟨_,_,_,a,b,c⟩
    obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order t a)
    refine ⟨_,b,?_⟩
    rcases r with rfl|r
    · exact c
    exact r₀.to_left (r₀.origin s t) (frm.tree.back m b) c r q
  rintro ⟨_,b,c⟩
  refine ⟨_,_,_,t,b,?_⟩
  rcases r with rfl|r
  · exact c
  exact r₀.to_left p (frm.tree.back m b) c r (r₀.coordinates t).1

omit r₀ in
theorem Exposed.child (l : mem i d) (v : mem x i) :
    ∃ j, lookup p₀ i j ∧ Le x j := by
  obtain ⟨⟨_,n,p⟩,_⟩ := tail₀
  exact frm.tree.over s n.1 p (n.2 _ l) v

omit tail₀ [Nonempty R] in
theorem sibling_back (p : Sibling p₀ g h v w) : mem w v := by
  obtain ⟨_,_,_,l,b,c⟩ := p
  exact r₀.increasing s c (r₀.origin s l) (frm.tree.back (r₀.coordinates l).2.1 b)

omit tail₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem sibling_single : Single (Sibling p₀ g h) := by
  rintro v y z ⟨_,_,_,l,b,c⟩ ⟨_,_,_,k,p,q⟩
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order l k)
  obtain rfl := frm.tree.single b p
  exact r₀.single _ c q

#print axioms sibling_iff
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
