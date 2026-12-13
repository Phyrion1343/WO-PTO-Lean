import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Ordinal.Basic

/-! Reflection with static levels. A finite set of levels suffices to
state all true requested atoms in the finite diagram. -/
namespace TBMS.PTO

structure Static {X : Type} (L : Nat → Nat → Prop) (R : X → X → Prop) where
  edge : Nat → X → X → Prop
  p : X
  E : X
  lt : R p E
  valid : ∀ {i x y}, edge i x y → R x y
  weaken : ∀ {i j x y}, edge i x y → L j i → edge j x y
  trans : ∀ {i x y z}, edge i x y → edge i y z → edge i x z
  initial : ∀ i, edge i p E
  reflect : ∀ {n} (f : Fin n → X) (c : Fin n) {θ u} (qs : Finset Nat),
    (∀ a b, a < b → R (f a) (f b)) → (∀ a, R (f a) u) → edge θ (f c) u →
    ∃ g : Fin n → X, (∀ a b, a < b → R (g a) (g b)) ∧ (∀ a, R (g a) (f c)) ∧
      (∀ a, a < c → g a = f a) ∧ (∀ i ∈ qs, ∀ a b, edge i (f a) (f b) → edge i (g a) (g b)) ∧
      (∀ i ∈ qs, L i θ → ∀ a, edge i (f a) u → edge i (g a) (f c))

end TBMS.PTO

