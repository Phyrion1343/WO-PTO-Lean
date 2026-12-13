import OneYTruth.PairPTO.Finitary
import OneYTruth.PairPTO.Canonical
import OneYTruth.PairPTO.Uniform

/-!
# A conditional reduction of WO spectra to single fragments

K is any calculus with finitary rules, F is a family of sentences,
and C is a family of genuine computable well-orders. The two directions
of the equivalence and the single-fragment calibration concern exactly
the same program index.

The parameters below do not instantiate ACA₀ syntax, formalize a proof
of the ACA₀ equivalences, or prove an ordinal analysis of ACA₀+WO.
They isolate the consequences of these inputs for a union of fragments.
-/
namespace OneY.PairPTO.Calibration

variable {S : Type}

/-- A proven WO has a total program on pairs of natural numbers,
an actual well-order, and a derivation about this very program. -/
def Proven (K : Calculus S) (Γ : Set S) (P : Presentation) : Prop :=
  Derives K Γ (K.wo P.index)

/-- The set of order types of actual computable well-orders on ℕ whose
corresponding WO sentences are provable from the specified extra axioms. -/
def spectrum (K : Calculus S) (Γ : Set S) : Set Ordinal.{0} :=
  {o | ∃ P : Presentation, Proven K Γ P ∧ P.otp = o}

/-- Each equivalence is between two singleton extensions of the same base.
Indices in this file are zero based. For the sparse pair application
the displayed index n therefore corresponds to the positive fragment n+1. -/
structure Bridge (K : Calculus S) (F : Nat → S) (C : Nat → Presentation) : Prop where
  forward : ∀ n, Derives K {F n} (K.wo (C n).index)
  backward : ∀ n, Derives K {K.wo (C n).index} (F n)
  down : ∀ n, Derives K {F (n+1)} (F n)

/-- Parameter for the exact single-WO analysis, required only on the
particular family of presentations being used. -/
def single (K : Calculus S) (C : Nat → Presentation) : Prop :=
  ∀ n, IsLUB (spectrum K {K.wo (C n).index}) (epsilonAbove (C n).otp)

/-- A weaker input, needing only the upper side of the single-WO analysis. -/
def upper (K : Calculus S) (C : Nat → Presentation) : Prop :=
  ∀ n, epsilonAbove (C n).otp ∈ upperBounds (spectrum K {K.wo (C n).index})

variable {K : Calculus S} {F : Nat → S} {C : Nat → Presentation} {a : Ordinal.{0}}

theorem single.upper (h : single K C) : upper K C := fun n => (h n).1

theorem Bridge.fragment (h : Bridge K F C) (n : Nat) (φ : S) :
    Derives K {F n} φ ↔ Derives K {K.wo (C n).index} φ :=
  ⟨fun d => d.single_cut (h.backward n), fun d => d.single_cut (h.forward n)⟩

theorem Bridge.range_iff (h : Bridge K F C) (φ : S) :
    Derives K (Set.range F) φ ↔ ∃ n, Derives K {K.wo (C n).index} φ :=
  (Derives.range_iff h.down).trans (exists_congr fun n => h.fragment n φ)

theorem Bridge.spectrum_eq (h : Bridge K F C) :
    spectrum K (Set.range F) = ⋃ n, spectrum K {K.wo (C n).index} := by
  ext o
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨P,d,rfl⟩
    obtain ⟨n,dn⟩ := (h.range_iff _).mp d
    exact ⟨n,P,dn,rfl⟩
  · rintro ⟨n,P,d,rfl⟩
    exact ⟨P,(h.range_iff _).mpr ⟨n,d⟩,rfl⟩

theorem Bridge.otp_mem (h : Bridge K F C) (n : Nat) :
    (C n).otp ∈ spectrum K (Set.range F) :=
  ⟨C n,(Derives.range_iff h.down).mpr ⟨n,h.forward n⟩,rfl⟩

theorem Bridge.bound (h : Bridge K F C) (one : upper K C)
    (ub : ∀ n, epsilonAbove (C n).otp ≤ a) :
    a ∈ upperBounds (spectrum K (Set.range F)) := by
  rw [h.spectrum_eq]
  intro o ho
  obtain ⟨n,e⟩ := Set.mem_iUnion.mp ho
  exact (one n e).trans (ub n)

theorem calibrate (h : Bridge K F C) (one : single K C)
    (lub : IsLUB (Set.range fun n => epsilonAbove (C n).otp) a) :
    IsLUB (spectrum K (Set.range F)) a := by
  refine ⟨h.bound one.upper (fun n => lub.1 ⟨n,rfl⟩),?_⟩
  intro b hb
  rw [h.spectrum_eq] at hb
  apply lub.2
  rintro _ ⟨n,rfl⟩
  exact (one n).2 (fun _ e => hb (Set.mem_iUnion.mpr ⟨n,e⟩))

/-- It suffices that the original orders are cofinal. No realization
of ordinals close to ε above each individual order is needed. -/
theorem calibrate_upper (h : Bridge K F C) (one : upper K C)
    (ub : ∀ n, epsilonAbove (C n).otp ≤ a)
    (cofinal : IsLUB (Set.range fun n => (C n).otp) a) :
    IsLUB (spectrum K (Set.range F)) a := by
  refine ⟨h.bound one ub,?_⟩
  intro b hb
  apply cofinal.2
  rintro _ ⟨n,rfl⟩
  exact hb (h.otp_mem n)

/-- An external family of programs for the canonical sparse orders. -/
noncomputable def pair : Nat → Presentation :=
  Presentation.family (fun n => Sparse.Code.lt (n+1)) Sparse.Code.uniform_lt codeOrder

theorem pair_indices : Primrec (fun n => (pair n).index) :=
  Presentation.primrec_indices (fun n => Sparse.Code.lt (n+1)) Sparse.Code.uniform_lt codeOrder

theorem pair_type (n : Nat) : (pair n).otp = kappa (n+1) := code_type n

theorem pair_cofinal : IsLUB (Set.range fun n => (pair n).otp) alpha := by
  simp_rw [pair_type]
  exact kappa_lub

theorem pair_calibrate (K : Calculus S) (F : Nat → S)
    (h : Bridge K F pair) (one : single K pair) :
    IsLUB (spectrum K (Set.range F)) alpha :=
  calibrate h one code_lub

theorem pair_calibrate_upper (K : Calculus S) (F : Nat → S)
    (h : Bridge K F pair) (one : upper K pair) :
    IsLUB (spectrum K (Set.range F)) alpha :=
  calibrate_upper h one (fun n => code_lub.1 ⟨n,rfl⟩) pair_cofinal

end OneY.PairPTO.Calibration

#print axioms OneY.PairPTO.Calibration.pair_indices
#print axioms OneY.PairPTO.Calibration.pair_calibrate
#print axioms OneY.PairPTO.Calibration.pair_calibrate_upper
