import OneYTruth.Gap.LexProgram

/-!
# Lower route via a single reflection sentence at a time

This route dispenses with a proof of the full seed order and with its
one-point extension. In each dimension and for each finite band count
a single closed sentence suffices for a cofinal proof over ACA₀. Even the
index of the thin theory interpreting that proof may depend on both
parameters. There is no uniform reflection axiom in this argument.
-/
namespace OmegaY.PTO.Gap.Single
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second

/-- Only the specified reflection sentence is used. Arithmetic truth is
eliminated, so we allow the resulting recursive presentation to change. -/
theorem one (k r : ℕ) :
    ∃ P, Proven aca₀ {Sentence.scheme k r} P ∧ type (Fair.Lt k r) ≤ P.otp := by
  have d : Proven arithmeticTruth {Sentence.scheme k r} (Fair.Code.presentation k r) := by
    apply complete
    intro N i W D non base hyp
    exact induction_valid (Sentence.induction ⟨non,base⟩ k r (hyp _ rfl))
  obtain ⟨P,h,e⟩ := cofinal_proofs pa_extends (Fair.Code.primitive k r) d
  exact ⟨P,h,(Fair.type_eq_mu k r).trans_le (by rw [← Fair.Code.otp]; exact e)⟩

/-- In particular, the union of the spectra of the *singletons* is cofinal
in the fixed seed, without assuming that different bands can be nested
by a derivation in the object theory. -/
theorem fixed (n : ℕ) :
    IsLUB (Set.range fun r => woPTO aca₀ {Sentence.scheme (n+1) r}) (b (n+2)) := by
  have bd (r) : b (n+2) ∈ upperBounds (spectrum aca₀ {Sentence.scheme (n+1) r}) := by
    rintro _ ⟨P,h,rfl⟩
    have full : Proven aca₀ (theoryAt (n+1)) P :=
      Derives.mono h (Set.singleton_subset_iff.mpr ⟨r,rfl⟩)
    exact (Final.fixed_strict seven n full).le
  constructor
  · rintro _ ⟨r,rfl⟩
    exact csSup_le' (bd r)
  · intro z hz
    apply (fixed_fair_lub (n+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨P,h,p⟩ := one (n+1) r
    exact p.trans ((le_csSup ⟨_,bd r⟩ ⟨P,h,rfl⟩).trans (hz ⟨r,rfl⟩))

/-- The concrete target is already cofinal with *individual* ACA₀
extensions, with no inference from a combined scheme to a singleton. -/
theorem all :
    (⨆ n : ℕ, ⨆ r, woPTO aca₀ {Sentence.scheme (n+1) r}) = omegaType := by
  simp_rw [(fixed _).ciSup_eq]
  exact (seeds_cofinal 2).ciSup_eq

/-- The same cofinality holds when the object theory must prove both
Boolean totality and strict linearity. Here we can even choose a program
whose code uses no unbounded search. -/
theorem one_strong (k r : ℕ) :
    ∃ P, NoSearch P.index ∧ Proven strongBase {Sentence.scheme k r} P ∧
      type (Fair.Lt k r) ≤ P.otp := by
  have d : Proven arithmeticTruth {Sentence.scheme k r} (Fair.Code.presentation k r) := by
    apply complete
    intro N i W D non base hyp
    exact induction_valid (Sentence.induction ⟨non,base⟩ k r (hyp _ rfl))
  obtain ⟨P,t,h,e⟩ := strong_cofinal (Fair.Code.primitive k r) d
  exact ⟨P,t,h,(Fair.type_eq_mu k r).trans_le (by rw [← Fair.Code.otp]; exact e)⟩

theorem fixed_strong (n : ℕ) :
    IsLUB (Set.range fun r => woPTO strongBase {Sentence.scheme (n+1) r}) (b (n+2)) := by
  have bd (r) : b (n+2) ∈ upperBounds (spectrum strongBase {Sentence.scheme (n+1) r}) := by
    rintro _ ⟨P,h,rfl⟩
    have full : Proven aca₀ (theoryAt (n+1)) P :=
      Derives.mono (strong_sub h) (Set.singleton_subset_iff.mpr ⟨r,rfl⟩)
    exact (Final.fixed_strict seven n full).le
  constructor
  · rintro _ ⟨r,rfl⟩
    exact csSup_le' (bd r)
  · intro z hz
    apply (fixed_fair_lub (n+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨P,_,h,p⟩ := one_strong (n+1) r
    exact p.trans ((le_csSup ⟨_,bd r⟩ ⟨P,h,rfl⟩).trans (hz ⟨r,rfl⟩))

theorem all_strong :
    (⨆ n : ℕ, ⨆ r, woPTO strongBase {Sentence.scheme (n+1) r}) = omegaType := by
  simp_rw [(fixed_strong _).ciSup_eq]
  exact (seeds_cofinal 2).ciSup_eq

variable {S : Type} {C : Calculus S} {Γ : Set S}

/-- A local proof translator only has to respect base axioms, one
additional sentence, inference rules and the WO formula. -/
structure Interpretation (C : Calculus S) (Γ : Set S) (k r : ℕ) where
  tr : Formula → S
  base : ∀ φ ∈ aca₀.base, Derives C Γ (tr φ)
  reflection : Derives C Γ (tr (Sentence.scheme k r))
  rule : ∀ {m} {p : Fin m → Formula} {φ}, aca₀.rule m p φ →
    (∀ a, Derives C Γ (tr (p a))) → Derives C Γ (tr φ)
  wo : ∀ P : Presentation, Derives C Γ (tr (aca₀.wo P.index)) → Proven C Γ P

variable {k r : ℕ}

theorem Interpretation.transfer (h : Interpretation C Γ k r)
    {P : Presentation} (p : Proven aca₀ {Sentence.scheme k r} P) : Proven C Γ P := by
  apply h.wo
  have transfer {φ} (d : Derives aca₀ {Sentence.scheme k r} φ) : Derives C Γ (h.tr φ) := by
    induction d with
    | base a => exact h.base _ a
    | hyp a => rw [Set.mem_singleton_iff.mp a]; exact h.reflection
    | rule a _ ih => exact h.rule a ih
  exact transfer p

theorem Interpretation.witness (h : Interpretation C Γ k r) :
    ∃ P, Proven C Γ P ∧ type (Fair.Lt k r) ≤ P.otp := by
  obtain ⟨P,p,l⟩ := one k r
  exact ⟨P,h.transfer p,l⟩

/-- StrongWO translation suffices. Totality and linearity may be used
by the interpretation. We only transfer primitive recursive orders. -/
structure StrongInterpretation (C : Calculus S) (Γ : Set S) (k r : ℕ) where
  tr : Formula → S
  base : ∀ φ ∈ strongBase.base, Derives C Γ (tr φ)
  reflection : Derives C Γ (tr (Sentence.scheme k r))
  rule : ∀ {m} {p : Fin m → Formula} {φ}, strongBase.rule m p φ →
    (∀ a, Derives C Γ (tr (p a))) → Derives C Γ (tr φ)
  wo : ∀ P : Presentation, NoSearch P.index →
    Derives C Γ (tr (strongBase.wo P.index)) → Proven C Γ P

theorem StrongInterpretation.witness (h : StrongInterpretation C Γ k r) :
    ∃ P, Proven C Γ P ∧ type (Fair.Lt k r) ≤ P.otp := by
  obtain ⟨P,ns,p,l⟩ := one_strong k r
  have transfer {φ} (d : Derives strongBase {Sentence.scheme k r} φ) :
      Derives C Γ (h.tr φ) := by
    induction d with
    | base a => exact h.base _ a
    | hyp a => rw [Set.mem_singleton_iff.mp a]; exact h.reflection
    | rule a _ ih => exact h.rule a ih
  exact ⟨P,h.wo P ns (transfer p),l⟩

def Interpretation.toStrong (h : Interpretation C Γ k r) :
    StrongInterpretation C Γ k r where
  tr := h.tr
  base := h.base
  rule := h.rule
  reflection := h.reflection
  wo P _ d := by
    apply h.wo
    have l : Derives aca₀ {strongBase.wo P.index} (aca₀.wo P.index) :=
      strong_sub (A := P) (Derives.hyp (Set.mem_singleton _))
    have transfer {φ} (a : Derives aca₀ {strongBase.wo P.index} φ) : Derives C Γ (h.tr φ) := by
      induction a with
      | base a => exact h.base _ a
      | hyp a => rw [Set.mem_singleton_iff.mp a]; exact d
      | rule a _ ih => exact h.rule a ih
    exact transfer l

/-- The two parameters may select entirely different target theories.
There is no assumption that the sequence of theories is monotone. -/
theorem comparison (C : ℕ → Calculus S) (G : ℕ → Set S)
    (lower : ∀ n r, ∃ i, Nonempty (StrongInterpretation (C i) (G i) (n+1) r))
    (upper : ∀ i P, Proven (C i) (G i) P → ∃ d, Heap.State.Translates d P.lt) :
    (⨆ i, woPTO (C i) (G i)) = omegaType := by
  have bd (i : ℕ) : omegaType ∈ upperBounds (spectrum (C i) (G i)) := by
    rintro _ ⟨P,h,rfl⟩
    obtain ⟨d,m⟩ := upper i P h
    obtain ⟨r,p⟩ := m.realizes
    exact (fair_ceiling (Challenge.compiles p)).trans ((fixed_fair_lt d r).trans (rho_lt (root _))).le
  have lub : IsLUB (Set.range fun i => woPTO (C i) (G i)) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact csSup_le' (bd i)
    · intro z hz
      apply (seeds_cofinal 2).2
      rintro _ ⟨n,rfl⟩
      apply (fixed_fair_lub (n+1)).2
      rintro _ ⟨r,rfl⟩
      obtain ⟨i,⟨I⟩⟩ := lower n r
      obtain ⟨P,p,l⟩ := I.witness
      have w : P.otp ≤ woPTO (C i) (G i) := le_csSup ⟨_,bd i⟩ ⟨P,p,rfl⟩
      exact l.trans (w.trans (hz ⟨i,rfl⟩))
  exact lub.ciSup_eq

#print axioms one
#print axioms one_strong
#print axioms all_strong
#print axioms Interpretation.toStrong
#print axioms fixed
#print axioms all
#print axioms Interpretation.transfer
#print axioms comparison
end OmegaY.PTO.Gap.Single
