import OneYTruth.WeakTR.PortSumGood

/-! Only the initial tile of an old root can be a root of the forest after ordinary or heated copying. -/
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


def Hooks (D : Class₂ A) (v p q : Obj A) :=
  ∀ ⦃i w z⦄, D i w → (lookup q w z ↔ (RootAt p i ∧ z = v) ∨ ∃ j, lookup p i j ∧ D j z)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Parcel.hooks (p : Parcel D v d p₀ f l₀ e p₁ f' l₁) :
    Hooks D v p₀ p₁ := fun _ _ _ h => p.parent h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.attach (p : Suffix D u d e) (k : Hooks D v p₀ p₁)
    (l : ∀ i j z, D i j → lookup l₀ i z → lookup l₁ j z)
    (w : ∀ i j x y, D i j → lookup f i x → lookup f' j y → Transport Eq D x y) :
    Parcel D v d p₀ f l₀ e p₁ f' l₁ :=
  ⟨p.low,p.single,fun t => p.into t,p.total,fun t r => p.lt t r,
    fun t => k t,fun t r => l _ _ _ t r,fun t r q => w _ _ _ _ t r q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Preserved.replaced_before (q : Preserved p₀ f l₀ x p₁ f' l₁)
    (m : Le u x) (o : IsOrd x) (v₀' : mem v u) :
    Replaced u v p₀ f l₀ p₁ f' l₁ := by
  refine ⟨fun _ _ p => (q.parent (m.down o p)).symm,
    fun _ p _ => (q.word (m.down o p)).symm,
    fun _ p _ _ => (q.label (m.down o p)).symm,?_⟩
  rintro k ⟨_,p⟩
  exact ⟨_,(q.label (m.down o v₀')).mp p⟩

variable (sm : AddressMap x u a b g e h) (tree : Preorder (lookup p₀) d)
    (last : mem u d) (path : Trace (lookup p₀) u x)
include sm tree last path

theorem AddressMap.root_tile (ed : Edges p₀ g x u p₂) (t : lookup g (pair k i) v) :
    RootAt p₂ v ↔ k = zero A ∧ RootAt p₀ i := by
  have m := (sm.coordinates t).2.1
  have n := (sm.coordinates t).1
  have origin := sm.origin s t
  unfold RootAt
  rw [Encodes.eq ed]
  rcases at_zero (n.ord sm.count) with h|h
  · subst k
    obtain rfl := sm.pos.domain.single t (sm.initial s m)
    simp only [bottom_initial_iff s sm tree last m,true_and]
  refine iff_of_false (fun r => ?_) (fun p => SetTree.irrefl _ (p.1 ▸ h))
  rcases (sm.coordinates t).2.2.resolve_left (fun e => SetTree.irrefl _ (e ▸ h)) with l|l
  · obtain ⟨_,p,_⟩ := tree.over s last path (.inl m) l
    obtain ⟨_,_,q⟩ := bottom_nonroot s tree sm last path n m
      (fun e => SetTree.irrefl _ (e ▸ l)) origin p
    exact r _ q
  subst i
  obtain ⟨_,p⟩ := precedes (n.up (omega_ord _) sm.copies) h
  obtain ⟨_,_,_,_,_,_,q⟩ := bottom_parent s tree sm last path n p origin
  exact r _ q

#print axioms AddressMap.root_tile

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
