import OneYTruth.WeakTR.PortBottom

/-! Verification of preorder across a seam. A new bottom edge only spans the end of the preceding copy. -/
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


variable (b₀' : Preorder K d) (r₀ : AddressMap x u a b g e h)
    (u₀' : mem u d) (q₀' : Trace K u x)
include b₀' r₀ u₀' q₀'

omit q₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem bottom_regular (l : lookup g (pair k y) w) (r : lookup g (pair k i) v)
    (m : K i y) (n : mem z v) (o : mem w z) :
    ∃ j, Bottom K g x u z j ∧ Le w j := by
  obtain ⟨i',p,q,t⟩ := r₀.between l r o n
  have a := b₀'.ord.1 _ u₀' _ (r₀.coordinates r).2.1
  obtain ⟨j,c,v⟩ := b₀'.interval _ _ _ a m t q
  have u := b₀'.back (b₀'.ord.1 _ a _ t) c
  have lt := r₀.ord.1 _ (r₀.coordinates p).2.1 _ u
  have g : k = zero A ∨ Le x y := (r₀.coordinates l).2.2
  have y₀ := member_ord r₀.ord (r₀.coordinates p).2.1
  have i₀ : k = zero A ∨ i' ≠ x := by
    rcases g with s|s
    · exact .inl s
    exact .inr (fun e => SetTree.irrefl _ (e ▸ s.up y₀ q))
  obtain ⟨_,b,_⟩ := r₀.total (r₀.coordinates p).1 lt (g.imp id
    (fun h => h.chain v (member_ord r₀.ord lt)))
  refine ⟨_,⟨_,_,p,.inl ⟨i₀,_,c,b⟩⟩,?_⟩
  rcases v with h|rfl
  · exact .inl ((r₀.lt l b).mpr (.inr ⟨rfl,h⟩))
  exact .inr (r₀.pos.domain.single l b)

theorem bottom_cross (l : lookup g (pair k y) w) (r : lookup g (pair k' x) v)
    (m : K u y) (p : Register.Later k k') (n : mem z v) (o : mem w z) :
    ∃ j, Bottom K g x u z j ∧ Le w j := by
  obtain ⟨i',b,q⟩ := r₀.previous l r p o n
  have t := (r₀.coordinates b).2.1
  obtain ⟨j,c,v⟩ := b₀'.interval _ _ _ u₀' m t q
  have lt := b₀'.back (b₀'.ord.1 _ u₀' _ t) c
  have j₀ := r₀.ord.1 _ t _ lt
  have y₀ := member_ord r₀.ord t
  obtain ⟨_,a,e⟩ := b₀'.over s u₀' q₀' (.inr rfl) r₀.first
  obtain rfl := b₀'.single a m
  have i₀ : i' ≠ x := fun g => SetTree.irrefl _ (g ▸ e.up y₀ q)
  obtain ⟨_,l',_⟩ := r₀.total (r₀.coordinates b).1 j₀
    (.inr (e.chain v (member_ord r₀.ord j₀)))
  refine ⟨_,⟨_,_,b,.inl ⟨.inr i₀,_,c,l'⟩⟩,?_⟩
  rcases v with h|rfl
  · exact .inl ((r₀.lt l l').mpr (.inr ⟨rfl,h⟩))
  exact .inr (r₀.pos.domain.single l l')

theorem bottom_order : Preorder (Bottom K g x u) e := by
  refine ⟨bottom_row s b₀' r₀ u₀',?_⟩
  rintro v w z _ ⟨_,_,l,⟨_,_,c,b⟩|⟨rfl,_,_,q,c,b⟩⟩ m n
  · exact bottom_regular b₀' r₀ u₀' b l c m n
  exact bottom_cross s b₀' r₀ u₀' q₀' b l c q m n

#print axioms bottom_order
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
