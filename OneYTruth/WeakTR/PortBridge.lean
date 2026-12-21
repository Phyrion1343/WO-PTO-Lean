import OneYTruth.WeakTR.PortTraceMap

/-! §1.3, equation (3). A row of one copy, with its own seam. The segment before the first column is fixed by the renaming. -/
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

/-- A row restricted to the strict prefix before the old payer u.
Every edge in it leads to a strictly earlier address. -/
structure Row (K : Class₂ A) (u : Obj A) : Prop where
  ord : IsOrd u
  low : WRel K
  single : Single K
  back : ∀ ⦃i j⦄, mem i u → K i j → mem j i

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Row.inside (p : Row K u) : Internal K u :=
  fun _ _ m k => p.ord.1 _ m _ (p.back m k)

structure Copy (K J D : Class₂ A) (x u : Obj A) : Prop where
  pivot : mem x u
  low : WRel D
  single : Single D
  full : ∀ i, mem i u → ∃ y, D i y
  fixed : ∀ i, mem i x → D i i
  same : ∀ i v j, mem i u → i ≠ x → D i v → K i j → ∃ z, D j z ∧ J v z

def Returns (K J : Class₂ A) (x v : Obj A) :=
  ∀ y, K x y → Trace J v y

variable (p₀' : Row K u) (r₀ : WRel J) (a₀ : Copy K J D x u)
include p₀' r₀ a₀

theorem Copy.until_root (h : Trace K y x) (l : mem y u) (m : D y v) (n : D x w) :
    Trace J v w := by
  refine h.lift s p₀'.inside l p₀'.low a₀.low r₀ a₀.single m n ?_
  intro i j v k e _ z g
  obtain ⟨_,f,l⟩ := a₀.same i v j k z g e
  exact ⟨_,f,.edge l⟩

theorem Copy.through_root (h : Trace K y z) (l : mem y u) (m : D y v) (n : D z w)
    (back : ∀ u, D x u → Returns K J x u) : Trace J v w := by
  refine h.lift s p₀'.inside l p₀'.low a₀.low r₀ a₀.single m n ?_
  intro i j v k e _ _ g
  by_cases b : i = x
  · subst i
    exact ⟨j,a₀.fixed _ (p₀'.back k e),back _ g _ e⟩
  obtain ⟨_,f,l⟩ := a₀.same i v j k b g e
  exact ⟨_,f,.edge l⟩

/-- A low seam first crosses the *preceding* copy. Only after that
crossing may the preceding copy's own return property be used. -/
theorem Copy.low_return (l : mem y u) (q : Trace K y x)
    (h : D y v) (m : D x w) (e : J z v) (back : Returns K J x w) :
    Returns K J x z :=
  fun i k => (Trace.edge e).trans ((a₀.until_root s p₀' r₀ q l h m).trans (back i k))

omit p₀' r₀ a₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem high_return (h : ∀ y, K x y → J v y) : Returns K J x v :=
  fun y k => .edge (h y k)

#print axioms Copy.low_return
#print axioms Copy.through_root
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
