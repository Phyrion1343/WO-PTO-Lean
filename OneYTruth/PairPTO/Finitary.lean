import OneYTruth.PairPTO.Presentation
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite support for an external scheme of axioms

The sentence type, the base axioms, the finitary rule relation and the
translation from program codes to WO sentences are parameters. No specific
coding of second-order arithmetic or choice of inference rules is assumed.
-/

namespace OneY.PairPTO.Calibration

structure Calculus (S : Type) where
  base : Set S
  rule : ∀ n : Nat, (Fin n → S) → S → Prop
  wo : Nat.Partrec.Code → S

variable {S : Type}

/-- Finite derivations from a fixed base plus an arbitrary set of extra axioms. -/
inductive Derives (K : Calculus S) (Γ : Set S) : S → Prop
  | base {φ} : φ ∈ K.base → Derives K Γ φ
  | hyp {φ} : φ ∈ Γ → Derives K Γ φ
  | rule {n : Nat} {p : Fin n → S} {φ} :
      K.rule n p φ → (∀ i, Derives K Γ (p i)) → Derives K Γ φ

namespace Derives

variable {K : Calculus S} {Γ Δ : Set S} {φ : S}

theorem cut (d : Derives K Γ φ) (h : ∀ ψ ∈ Γ, Derives K Δ ψ) : Derives K Δ φ := by
  induction d with
  | base b => exact .base b
  | hyp e => exact h _ e
  | rule r _ ih => exact .rule r ih

theorem mono (d : Derives K Γ φ) (h : Γ ⊆ Δ) : Derives K Δ φ :=
  d.cut fun _ e => .hyp (h e)

theorem single_cut {ψ : S} (d : Derives K {ψ} φ) (h : Derives K Δ ψ) : Derives K Δ φ :=
  d.cut fun _ e => (Set.mem_singleton_iff.mp e).symm ▸ h

theorem support (d : Derives K Γ φ) :
    ∃ t : Set S, t.Finite ∧ t ⊆ Γ ∧ Derives K t φ := by
  induction d with
  | base b => exact ⟨∅, Set.finite_empty, Set.empty_subset _, .base b⟩
  | @hyp ψ e =>
    exact ⟨{ψ}, Set.finite_singleton _, Set.singleton_subset_iff.mpr e, .hyp rfl⟩
  | @rule n p φ r _ ih =>
    choose t ht sub prove using ih
    refine ⟨⋃ i, t i, Set.finite_iUnion ht, Set.iUnion_subset sub, .rule r ?_⟩
    exact fun i => (prove i).mono (Set.subset_iUnion t i)

variable {F : Nat → S}

theorem weaken_index (down : ∀ n, Derives K {F (n+1)} (F n))
    {m n : Nat} (le : m ≤ n) : Derives K {F n} (F m) := by
  induction le with
  | refl => exact .hyp rfl
  | @step n _ ih => exact ih.single_cut (down n)

theorem bounded_support (down : ∀ n, Derives K {F (n+1)} (F n))
    {t : Set S} (fin : t.Finite) (sub : t ⊆ Set.range F) :
    ∃ n, ∀ ψ ∈ t, Derives K {F n} ψ := by
  induction t, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert ψ t _ _ ih =>
    obtain ⟨n,h⟩ := ih (Set.Subset.trans (Set.subset_insert ψ t) sub)
    obtain ⟨m,rfl⟩ := sub (Set.mem_insert ψ t)
    refine ⟨max m n,?_⟩
    intro χ e
    rcases Set.mem_insert_iff.mp e with rfl | a
    · exact weaken_index down (Nat.le_max_left _ _)
    · exact (h χ a).single_cut (weaken_index down (Nat.le_max_right _ _))

/-- The proof of each fixed sentence needs at most one fragment.
There is no object-language universal quantifier on the indices. -/
theorem range_iff (down : ∀ n, Derives K {F (n+1)} (F n)) :
    Derives K (Set.range F) φ ↔ ∃ n, Derives K {F n} φ := by
  constructor
  · intro d
    obtain ⟨t,fin,sub,h⟩ := d.support
    obtain ⟨n,absorb⟩ := bounded_support down fin sub
    exact ⟨n,h.cut absorb⟩
  · rintro ⟨n,d⟩
    exact d.mono (Set.singleton_subset_iff.mpr ⟨n,rfl⟩)

end Derives

end OneY.PairPTO.Calibration
