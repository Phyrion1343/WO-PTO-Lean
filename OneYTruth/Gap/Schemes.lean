import OneYTruth.Gap.Blocks

/-!
# Standard instances and one uniform axiom

This module works with the same finitary WO spectrum as the existing PTO
library, on actual presentations with domain ℕ. A conversion from a
presentation on a declared subdomain must be justified separately.
No identification of the abstract calculus with the thin theory is assumed.
-/
namespace OmegaY.PTO.Gap
open Ordinal OneY.PairPTO.Calibration

variable {S : Type} {C : Calculus S} {Γ : Set S} {A : ℕ → Set S} {k r : ℕ}

theorem union_finite (h : Monotone A) {φ : S} :
    Derives C (⋃ m, A m) φ ↔ ∃ m, Derives C (A m) φ := by
  constructor
  · intro d
    obtain ⟨t,f,sub,pr⟩ := d.support
    have cover : ∀ t : Set S, t.Finite → t ⊆ ⋃ m, A m → ∃ m, t ⊆ A m := by
      intro u hu
      induction u, hu using Set.Finite.induction_on with
      | empty => exact fun _ => ⟨0,Set.empty_subset _⟩
      | @insert x u _ _ ih =>
        intro w
        obtain ⟨i,l⟩ := Set.mem_iUnion.mp (w (Set.mem_insert x u))
        obtain ⟨j,p⟩ := ih ((Set.subset_insert x u).trans w)
        refine ⟨max i j, Set.insert_subset ?_ (p.trans (h (le_max_right i j)))⟩
        exact h (le_max_left i j) l
    obtain ⟨m,sm⟩ := cover t f sub
    exact ⟨m,pr.mono sm⟩
  · rintro ⟨m,d⟩
    exact d.mono (Set.subset_iUnion A m)

theorem union_spectrum (C : Calculus S) (h : Monotone A) :
    spectrum C (⋃ m, A m) = ⋃ m, spectrum C (A m) := by
  ext α
  constructor
  · rintro ⟨P,p,rfl⟩
    obtain ⟨m,d⟩ := (union_finite h).mp p
    exact Set.mem_iUnion.mpr ⟨m,P,d,rfl⟩
  · intro e
    obtain ⟨m,P,p,rfl⟩ := Set.mem_iUnion.mp e
    exact ⟨P,(union_finite h).mpr ⟨m,p⟩,rfl⟩

/-- Only local progress is needed. No computability or well-foundedness
assumption on the state transition relation is made. -/
def Compiles (k r : ℕ) (P : Presentation) : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] (W : Bands k (r+1) X),
    Strong W → ∃ T : Type, Nonempty (Run P.lt X T)

theorem fair_ceiling {P : Presentation} (h : Compiles k r P) :
    P.otp ≤ type (Fair.Lt k r) := by
  letI : IsWellOrder ℕ P.lt := P.wo
  obtain ⟨X,o,w,W,s,e,_⟩ := strong_fair k r
  obtain ⟨_,⟨run⟩⟩ := @h X o w W s
  exact run.bound.trans_eq e

theorem spectrum_bound
    (h : ∀ P, Proven C Γ P → ∃ r, Compiles k r P) :
    woPTO C Γ ≤ b (k+1) := by
  apply csSup_le'
  rintro _ ⟨P,p,rfl⟩
  obtain ⟨r,d⟩ := h P p
  exact (fair_ceiling d).trans (fixed_fair_lt k r).le

/-- A common band bound gives strictness, in contrast to the proof-dependent case. -/
theorem uniform_bound (h : ∀ P, Proven C Γ P → Compiles k r P) :
    woPTO C Γ < b (k+1) := by
  apply lt_of_le_of_lt _ (fixed_fair_lt k r)
  apply csSup_le'
  rintro _ ⟨P,p,rfl⟩
  exact fair_ceiling (h P p)

/-- The lower input consists of a cofinal family of actual WO proofs.
The upper input is a compiler for each finite fragment. -/
theorem standard_instances (h : Monotone A)
    (lower : ∀ α < b (k+1), ∃ m P, Proven C (A m) P ∧ α < P.otp)
    (upper : ∀ m P, Proven C (A m) P → ∃ r, Compiles k r P) :
    woPTO C (⋃ m, A m) = b (k+1) ∧
    IsLUB (Set.range fun m => woPTO C (A m)) (b (k+1)) := by
  have bd (m : ℕ) : b (k+1) ∈ upperBounds (spectrum C (A m)) := by
    rintro _ ⟨P,p,rfl⟩
    obtain ⟨r,d⟩ := upper m P p
    exact (fair_ceiling d).trans (fixed_fair_lt k r).le
  have bound : b (k+1) ∈ upperBounds (spectrum C (⋃ m, A m)) := by
    rw [union_spectrum C h]
    intro α p
    obtain ⟨m,q⟩ := Set.mem_iUnion.mp p
    exact bd m q
  constructor
  · apply le_antisymm (csSup_le' bound)
    apply le_of_forall_lt
    intro α l
    obtain ⟨m,P,p,a⟩ := lower α l
    refine a.trans_le (le_csSup ⟨_,bound⟩ ?_)
    rw [union_spectrum C h]
    exact Set.mem_iUnion.mpr ⟨m,P,p,rfl⟩
  · constructor
    · rintro _ ⟨m,rfl⟩
      exact csSup_le' (bd m)
    · intro β up
      apply le_of_forall_lt
      intro α l
      obtain ⟨m,P,p,a⟩ := lower α l
      have z : P.otp ≤ woPTO C (A m) := le_csSup ⟨_,bd m⟩ ⟨P,p,rfl⟩
      exact a.trans_le (z.trans (up ⟨m,rfl⟩))

/-- The lower obligations can alternatively be stated entirely in terms
of a fixed family of primitive recursive orders, independently of a
formalization of the mountain systems in the object theory. -/
theorem fair_calibration
    (lower : ∀ r, Proven C Γ (Fair.Code.presentation k r))
    (upper : ∀ P, Proven C Γ P → ∃ r, Compiles k r P) :
    woPTO C Γ = b (k+1) := by
  apply le_antisymm (spectrum_bound upper)
  apply (fixed_fair_lub k).2
  rintro _ ⟨r,rfl⟩
  have bd : BddAbove (spectrum C Γ) := by
    refine ⟨b (k+1),?_⟩
    rintro _ ⟨P,p,rfl⟩
    obtain ⟨n,d⟩ := upper P p
    exact (fair_ceiling d).trans (fixed_fair_lt k n).le
  apply le_csSup bd
  exact ⟨_,lower r,(Fair.Code.otp k r).trans (Fair.type_eq_mu k r).symm⟩

#print axioms fair_calibration
#print axioms union_spectrum
#print axioms uniform_bound
#print axioms spectrum_bound
#print axioms standard_instances
end OmegaY.PTO.Gap
