import OneYTruth.Gap.Uniform

/-!
# Target of the comparison: sup of the individual WO ordinals of G_k

Index n denotes dimension k=n+1. The calculus and its extra axioms may
vary with n. We never form their union. The hypotheses state the remaining
proof obligations. No axiom of a thin theory is assumed to be verified.
-/
namespace OmegaY.PTO.Gap
open Ordinal OneY.PairPTO.Calibration
variable {S : Type} (C : ℕ → Calculus S) (G : ℕ → Set S)

/-- For the supremum alone, each derivation can use its own dimension.
For the lower bound, an embedding suffices in place of a strict jump. -/
theorem sup_of_runs
    (lower : ∀ n, ∃ i P, Proven (C i) (G i) P ∧ b (n+2) ≤ P.otp)
    (upper : ∀ i P, Proven (C i) (G i) P → ∃ d r, Compiles d r P) :
    (⨆ i, woPTO (C i) (G i)) = omegaType := by
  have bd (i : ℕ) : omegaType ∈ upperBounds (spectrum (C i) (G i)) := by
    rintro _ ⟨P,h,rfl⟩
    obtain ⟨d,r,prog⟩ := upper i P h
    exact (fair_ceiling prog).trans ((fixed_fair_lt d r).trans (rho_lt (root _))).le
  have lub : IsLUB (Set.range fun i => woPTO (C i) (G i)) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact csSup_le' (bd i)
    · intro u hu
      apply (seeds_cofinal 2).2
      rintro _ ⟨n,rfl⟩
      obtain ⟨i,P,h,l⟩ := lower n
      have w : P.otp ≤ woPTO (C i) (G i) := le_csSup ⟨_,bd i⟩ ⟨P,h,rfl⟩
      exact l.trans (w.trans (hu ⟨i,rfl⟩))
  exact lub.ciSup_eq

/-- The stronger fixed-dimensional form uses the one-point extension
from the lower proof and k+1 coordinates in the upper proof. -/
theorem fixed_and_sup
    (lower : ∀ n, ∃ P, Proven (C n) (G n) P ∧ Order.succ (b (n+2)) ≤ P.otp)
    (upper : ∀ n P, Proven (C n) (G n) P → ∃ r, Compiles (n+2) r P) :
    (∀ n, b (n+2) < woPTO (C n) (G n) ∧ woPTO (C n) (G n) ≤ b (n+3)) ∧
    StrictMono (fun n => woPTO (C n) (G n)) ∧
    (∀ n, woPTO (C n) (G n) < omegaType) ∧
    (⨆ n, woPTO (C n) (G n)) = omegaType := by
  have hi (n) : woPTO (C n) (G n) ≤ b (n+3) := spectrum_bound (upper n)
  have lo (n) : b (n+2) < woPTO (C n) (G n) := by
    obtain ⟨P,h,s⟩ := lower n
    have bound : BddAbove (spectrum (C n) (G n)) := by
      refine ⟨b (n+3),?_⟩
      rintro _ ⟨Q,d,rfl⟩
      obtain ⟨r,prog⟩ := upper n Q d
      exact (fair_ceiling prog).trans (fixed_fair_lt _ _).le
    exact Order.succ_le_iff.mp (s.trans (le_csSup bound ⟨P,h,rfl⟩))
  obtain ⟨inc,lt,lub⟩ := of_interleaving _ lo hi
  exact ⟨fun n => ⟨lo n,hi n⟩,inc,lt,lub.ciSup_eq⟩

#print axioms sup_of_runs
#print axioms fixed_and_sup
end OmegaY.PTO.Gap
