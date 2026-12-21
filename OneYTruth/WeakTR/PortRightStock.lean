import OneYTruth.WeakTR.PortRightGroundPath

/-! Complete coverage of a working prefix by visible columns and charged strings. Empty labels have no interval. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
def Filed (J : Class₂ A) (x a e : Obj A) := J x (pair a e)
def HiddenAt (J : Class₂ A) (y : Obj A) :=
  ∃ x a e, Filed J x a e ∧ Le a y ∧ mem y e

structure Stock (M : ℕ) (ι : N) (K D J : Class₂ A) (l u : Obj A) : Prop where
  single : Single J
  read : ∀ {x v}, J x v → ∃ a e i m, v = pair a e ∧ D i x ∧ MarkAt l i m ∧
    Receipt ht₀ M ι K x a e m ∧ Le e u
  charge : ∀ {i x m}, D i x → MarkAt l i m → m ≠ zero A → ∃ v, J x v
  cover : ∀ {y}, Le (slot A 7) y → mem y u → (∃ i, D i y) ∨ HiddenAt J y

variable {ht₀ : ModelOf numberTruth B.test B.sets}
section
omit s [Nonempty R] [Nonempty O]
variable (st₀ : Stock ht₀ M ι₀ K D J l₀ u)
include st₀

theorem Stock.ticket (p : Filed J x a e) :
    ∃ i m, D i x ∧ MarkAt l₀ i m ∧ Receipt ht₀ M ι₀ K x a e m ∧ Le e u := by
  obtain ⟨_,_,i,m,r,q,h,v,w⟩ := st₀.read p
  obtain ⟨rfl,rfl⟩ := pair_split r
  exact ⟨i,m,q,h,v,w⟩

theorem Stock.opened (v : D i x) (q : MarkAt l₀ i m) (p : m ≠ zero A) :
    ∃ a e, Filed J x a e := by
  obtain ⟨_,r⟩ := st₀.charge v q p
  obtain ⟨_,_,_,_,rfl,_⟩ := st₀.read r
  exact ⟨_,_,r⟩

theorem Stock.clear (v : D i x) (q : MarkAt l₀ i m)
    (p : ∀ a e, Filed J x a e → False) : MarkAt l₀ i (zero A) := by
  by_cases t : m = zero A
  · exact t ▸ q
  obtain ⟨_,_,b⟩ := st₀.opened v q t
  exact (p _ _ b).elim
end

structure Board (M : ℕ) (ι : N) (K D J : Class₂ A) (d p f l : Obj A) : Prop where
  mt : Matches ht₀ M ι D d p f l
  stock : Stock ht₀ M ι K D J l (width ht₀ A M ι)

#print axioms Stock.ticket

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
