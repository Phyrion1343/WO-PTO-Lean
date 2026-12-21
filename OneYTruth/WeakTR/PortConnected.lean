import OneYTruth.WeakTR.PortPreserved

/-! A payment to the unique root yields another single tree. -/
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

def Rooted (K : Class₂ A) (d : Obj A) :=
  ∀ i, mem i d → i ≠ zero A → ∃ j, K i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Preorder.empty (o : Preorder K d) (m : mem (zero A) d) : ∀ i, ¬ K (zero A) i :=
  fun _ k => SetTree.zero _ _ (o.back m k)

variable (r₀ : AddressMap (zero A) u a b g e h)
include r₀

omit [Nonempty R] in
theorem rooted_bottom (o : Preorder K d) (n : mem u d) (p : Rooted K d) :
    Rooted (Bottom K g (zero A) u) e := by
  intro v m l
  obtain ⟨_,q⟩ := (r₀.pos.onto _).mp m
  obtain ⟨k,i,rfl,b₀,y,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain q)
  by_cases ii : i = zero A
  · subst i
    have z : mem (zero A) k := (at_zero (b₀.ord r₀.count)).resolve_left (by
      rintro rfl
      exact l (r₀.pos.domain.single q (r₀.initial s r₀.first)))
    obtain ⟨j,t⟩ := precedes (b₀.up (omega_ord _) r₀.copies) z
    obtain ⟨w,c⟩ := p _ n (fun h => SetTree.irrefl _ (h ▸ y))
    have x := o.back n c
    obtain ⟨_,g₀,_⟩ := r₀.total (.inl (b₀.down r₀.count t.1)) x
      (.inr (at_zero (member_ord r₀.ord x)).symm)
    exact ⟨_,_,_,q,.inr ⟨rfl,_,_,t,c,g₀⟩⟩
  have i₀ := o.ord.1 _ n _ y
  obtain ⟨w,c⟩ := p _ i₀ ii
  have x := r₀.ord.1 _ y _ (o.back i₀ c)
  obtain ⟨_,g₀,_⟩ := r₀.total b₀ x (.inr (at_zero (member_ord r₀.ord x)).symm)
  exact ⟨_,_,_,q,.inl ⟨.inr ii,_,c,g₀⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem rooted_first : mem (zero A) e := by
  obtain ⟨_,_,m⟩ := r₀.total (at_zero r₀.count).symm r₀.first (.inl rfl)
  exact Le.up (at_zero (member_ord (member_ord (omega_ord _) r₀.size) m)).symm
    (member_ord (omega_ord _) r₀.size) m

#print axioms rooted_bottom
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
