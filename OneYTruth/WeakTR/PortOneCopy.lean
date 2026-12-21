import OneYTruth.WeakTR.PortExpose

/-! With a single copy the sibling operation changes just the exposed root mark. -/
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


variable (zmap : AddressMap x d (zero A) b g e h)
include zmap

omit [Nonempty R] in
theorem one_tile (p : lookup g (pair k i) v) : k = zero A ∧ i = v := by
  obtain ⟨l,n,_⟩ := zmap.coordinates p
  obtain rfl := l.resolve_left (SetTree.zero _ _)
  exact ⟨rfl,zmap.pos.domain.single (zmap.initial s n) p⟩

omit [Nonempty R] in
theorem one_range : e = d := by
  apply SetTree.ext
  intro v
  refine (zmap.pos.onto v).trans ?_
  constructor
  · rintro ⟨u,q⟩
    obtain ⟨k,i,rfl,_,n,_⟩ := (zmap.tiles _).mp (zmap.pos.domain.domain q)
    exact (one_tile s zmap q).2 ▸ n
  exact fun n => ⟨_,zmap.initial s n⟩

variable (frm : Frame d p₀ f l₀)
include frm
omit [Nonempty R] in
theorem one_edges : SiblingEdges p₀ g h p₀ := by
  intro z
  rw [show mem z p₀ ↔ _ from frm.edges z]
  constructor
  · rintro ⟨i,y,rfl,n,p⟩
    exact ⟨_,_,rfl,_,_,_,zmap.initial s n,p,
      zmap.original s (frm.tree.inside _ _ n p)⟩
  rintro ⟨_,_,rfl,_,_,_,q,p,v⟩
  obtain ⟨rfl,rfl⟩ := one_tile s zmap q
  have n := (zmap.coordinates q).2.1
  obtain rfl := zmap.single _ v (zmap.original s (frm.tree.inside _ _ n p))
  exact ⟨_,_,rfl,n,p⟩

theorem one_words : SiblingWords f g h d f := by
  have r := initial_projection s (J:=Eq) (scene:=g) (g:=g) (h:=g) (a:=g) frm
  have m : Image h (zero A) = Stay d := by
    funext i v
    apply propext
    constructor
    · intro p
      have n := (zmap.eq _ _ _).mp p
      exact ⟨n.2.1,zmap.single _ (zmap.original s n.2.1) p⟩
    rintro ⟨l,rfl⟩
    exact zmap.original s l
  intro z
  rw [show mem z f ↔ _ from frm.full.1 z]
  constructor
  · rintro ⟨i,y,rfl,n,p⟩
    exact ⟨_,_,rfl,n,_,_,_,zmap.initial s n,p,m.symm ▸ r.word ⟨n,rfl⟩ p p⟩
  rintro ⟨i,w,rfl,n,_,_,_,q,p,u⟩
  obtain ⟨rfl,rfl⟩ := one_tile s zmap q
  rw [m] at u
  have eq := SetTree.ext (fun z => (u z).trans ((r.word ⟨n,rfl⟩ p p) z).symm)
  subst w
  exact ⟨_,_,rfl,n,p⟩

#print axioms one_edges
#print axioms one_words

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
