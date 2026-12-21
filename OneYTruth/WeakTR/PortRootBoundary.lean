import OneYTruth.WeakTR.PortRootPrefix

/-! Locate the last complete sibling in a nonempty prefix of a split at the root. -/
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


def RowEnd (g a e k u : Obj A) :=
  (k = a ∧ u = e) ∨ ∃ j, Register.Later k j ∧ lookup g (pair j (zero A)) u

variable (r₀ : AddressMap (zero A) d a b g e h)
include r₀

omit [Nonempty R] in
theorem Boundary.last (n : Boundary g e u) (nz : mem (zero A) u) :
    ∃ k v, RowEnd g a e k u ∧ lookup g (pair k (zero A)) v := by
  rcases n with rfl|⟨j,l⟩
  · obtain ⟨_,m,_⟩ := r₀.total (.inr rfl) r₀.first (.inr (.inr rfl))
    exact ⟨_,_,.inl ⟨rfl,rfl⟩,m⟩
  have o := (r₀.coordinates l).1
  have pos := (at_zero (o.ord r₀.count)).resolve_left (by
    rintro rfl
    obtain rfl := r₀.pos.domain.single l (r₀.initial s r₀.first)
    exact SetTree.irrefl _ nz)
  obtain ⟨k,t⟩ := precedes (o.up (omega_ord _) r₀.copies) pos
  obtain ⟨_,m,_⟩ := r₀.total (.inl (o.down r₀.count t.1)) r₀.first (.inr (.inr rfl))
  exact ⟨_,_,.inr ⟨_,t,l⟩,m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RowEnd.limit (p : RowEnd g a e k u) : Le u e := by
  rcases p with ⟨_,rfl⟩|⟨_,_,m⟩
  · exact .inr rfl
  exact .inl ((r₀.pos.onto _).mpr ⟨_,m⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RowEnd.before (p : RowEnd g a e k u) (m : lookup g (pair j i) w) :
    mem w u ↔ Le j k := by
  rcases p with ⟨rfl,rfl⟩|⟨_,l,t⟩
  · exact iff_of_true ((r₀.pos.onto _).mpr ⟨_,m⟩) (r₀.coordinates m).1
  rw [r₀.lt m t, lowers, before_mem l ((r₀.coordinates t).1.ord r₀.count)]
  exact ⟨fun q => q.resolve_right (fun h => SetTree.zero _ _ h.2), Or.inl⟩

omit [Nonempty R] in
theorem RowEnd.suffix (p : RowEnd g a e k u) (q : lookup g (pair k (zero A)) v) :
    Suffix (Image h k) v d u := by
  have tile {i w} (t : Image h k i w) :=
    r₀.block t (at_zero (member_ord r₀.ord ((r₀.eq _ _ _).mp t).2.1)).symm
  refine ⟨image_low s h k,r₀.single _,?_,fun _ n => r₀.full (r₀.coordinates q).1 n,
    ?_,?_,fun a b => (r₀.row_lt (tile a) (tile b)).symm⟩
  · intro i w t
    exact ⟨((r₀.eq _ _ _).mp t).2.1,(p.before r₀ (tile t)).mpr (.inr rfl)⟩
  · intro i w t n
    exact SetTree.zero _ _ ((r₀.row_lt (tile t) q).mp n)
  intro w n
  obtain ⟨_,l⟩ := (r₀.pos.onto _).mp ((p.limit r₀).down (member_ord (omega_ord _) r₀.size) n)
  obtain ⟨j,i,rfl,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain l)
  rcases (p.before r₀ l).mp n with t|rfl
  · exact .inl ((r₀.lt l q).mpr (.inl t))
  exact .inr ⟨_,r₀.origin s l⟩

#print axioms RowEnd.suffix

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
