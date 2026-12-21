import OneYTruth.WeakTR.PortSingleView

/-! The one-group rules allow a payment at the first real row. Only the root is locked against duplication. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


def AllRed (d l reds : Obj A) :=
  mem (zero A) reds ∧ ∀ i, mem i d → Ordinary l i → mem i reds

def PaidSingle (op cost K : Class₂ A) (n : ℕ) (b bound Θ₀ cap y z : Obj A) :=
  ∃ d p f l e q h t homes reds tickets, ∃ D : Class₂ A,
    z = Diagram d p f l ∧ AllRed d l reds ∧
    Display op cost n D b bound Θ₀ cap d p f l homes reds tickets e q h t ∧
    LockedPlay K bound y (Diagram e q h t)

def OrdinaryTurn (p f l u z : Obj A) :=
  ∃ x j t n, Ordinary l u ∧ Link f j u x ∧ ¬(x = zero A ∧ j = tag₁ A) ∧
    mem (zero A) n ∧ ListAt f u x j n t ∧ Result p f l u x j t z

def SingleTurn (d p f l z : Obj A) :=
  SplitMove (tag₁ A) d p f l z ∨ ∃ u, Bare d p l u ∧ u ≠ zero A ∧
    (Erase p f l u z ∨ OrdinaryTurn p f l u z ∨ (∃ x c, HeatStep d p f l u x c z) ∨
    Ordinary l u ∧ Link f (tag₁ A) u (zero A) ∧ ∃ m, IsOrd m ∧ Delta p f l u m z)

def SingleMove (x z : Obj A) :=
  Framed z ∧ ∃ d p f l, x = Diagram d p f l ∧ Frame d p f l ∧ SingleTurn d p f l z

omit [Nonempty R] in
theorem AllRed.rep (full : AllRed d l₀ reds) (map : AddressMap x u c a' g e h)
    (out : RepSet h reds reds') (init : Image h (zero A) (zero A) (zero A))
    (le : Le u d)
    (od : IsOrd d)
    (same : ∀ ⦃k i j⦄, Le k c → Image h k i j → Ordinary l₂ j → Ordinary l₀ i) :
    AllRed e l₂ reds' := by
  refine ⟨(out _).mpr ⟨_,_,init,full.1⟩,?_⟩
  intro j n o
  obtain ⟨_,_,l,r,q⟩ := map.all s n
  exact (out _).mpr ⟨_,_,q,full.2 _ (le.down od r) (same l q o)⟩

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
