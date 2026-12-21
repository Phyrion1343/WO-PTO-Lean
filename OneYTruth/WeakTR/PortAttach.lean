import OneYTruth.WeakTR.PortConnected

/-! The bottom edge at the seam is the old payer's edge, and all others are internal. -/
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
variable {root₀₀ root₀₁ root₀₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

def Attached (D K L J : Class₂ A) (u : Obj A) :=
  (∀ z w, D (zero A) z → (L z w ↔ K u w)) ∧
  (∀ i z w, D i z → i ≠ zero A → (L z w ↔ ∃ v, J i v ∧ D v w))

variable (r₀ : Rehang u a a' b b' g g' e e' h h')
    (data₀ : Input f d (zero A) u j a t)
    (o : Preorder K d) (root₀ : Rooted K d)
include r₀ data₀ o root₀

omit [Nonempty R] in
theorem Rehang.attached :
    Attached (Hang g g') K (Bottom K g (zero A) u) (Bottom K g' (zero A) u) u := by
  have n := (data₀.prior _ _ _ data₀.pay).1
  have q := bottom_single o r₀.large
  have m := o.empty (o.ord.1 _ n _ r₀.large.first)
  constructor
  · intro z w l
    obtain ⟨i,h⟩ := root₀ _ n (fun e => SetTree.irrefl _ (e ▸ r₀.large.first))
    refine ⟨fun b => ?_,r₀.first_parent s data₀ l o⟩
    obtain rfl := q b (r₀.first_parent s data₀ l o h)
    exact h
  intro i z w l i₀
  constructor
  · intro k
    obtain ⟨v,v₀⟩ := rooted_bottom s r₀.small o n root₀ _ (r₀.into l).1 i₀
    obtain ⟨w',h,g⟩ := r₀.bottom l v₀ m
    obtain rfl := q k g
    exact ⟨_,v₀,h⟩
  rintro ⟨v,g,h⟩
  obtain ⟨w',h',t⟩ := r₀.bottom l g m
  obtain rfl := r₀.single h h'
  exact t

#print axioms Rehang.attached
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
