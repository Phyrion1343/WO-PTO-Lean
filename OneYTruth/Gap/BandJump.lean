import OneYTruth.Gap.Single

/-!
# Strict growth of finite fragments in the band count

The lower endpoint is non-strict. It does not take an internal embedding
between the reflection sentences to prove a strict jump in the WO spectrum.
The proof works for any finite collection with a largest band count.
-/
namespace OmegaY.PTO.Gap.Single
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second

def upto (k r : ℕ) : Set Formula :=
  {φ | ∃ i ≤ r, Sentence.scheme k i = φ}

theorem fair_mono (n : ℕ) : StrictMono (fun r => type (Fair.Lt (n+1) r)) :=
  strictMono_nat_of_lt_succ (fun r => (epsilonAbove_lt _).trans (Fair.next_band n r))

/-- The size of the model required by the obstruction argument is fixed
before we choose the proof or even the program index. -/
theorem cap {n r : ℕ} {Γ : Set Formula} (sub : Γ ⊆ upto (n+1) r) {P : Presentation}
    (p : Proven aca₀ Γ P) :
    P.otp ≤ epsilonAbove (type (Fair.Lt (n+1) r)) := by
  have e (i) : (Fair.Code.presentation (n+1) i).otp = type (Fair.Lt (n+1) i) := rfl
  apply obstruction pa_correct (by rw [← e]; exact omega_otp _) P p
  intro M φ h
  obtain ⟨i,l,rfl⟩ := sub h
  exact fair_sat (n+1) M i ((e i).trans_le ((fair_mono n).monotone l))

/-- The same bounds cover the singleton, any intervening subfamily and
the full prefix of sentences. -/
theorem sandwich {n r : ℕ} {Γ : Set Formula} (last : Sentence.scheme (n+1) r ∈ Γ)
    (sub : Γ ⊆ upto (n+1) r) :
    type (Fair.Lt (n+1) r) ≤ woPTO strongBase Γ ∧
      woPTO strongBase Γ ≤ woPTO aca₀ Γ ∧
      woPTO aca₀ Γ ≤ epsilonAbove (type (Fair.Lt (n+1) r)) ∧
      epsilonAbove (type (Fair.Lt (n+1) r)) < type (Fair.Lt (n+1) (r+1)) := by
  have bd : epsilonAbove (type (Fair.Lt (n+1) r)) ∈ upperBounds (spectrum aca₀ Γ) := by
    rintro _ ⟨P,p,rfl⟩
    exact cap sub p
  have small : spectrum strongBase Γ ⊆ spectrum aca₀ Γ := by
    rintro _ ⟨P,p,rfl⟩
    exact ⟨P,strong_sub p,rfl⟩
  have bs : BddAbove (spectrum aca₀ Γ) := ⟨_,bd⟩
  obtain ⟨P,_,p,l⟩ := one_strong (n+1) r
  have q : Proven strongBase Γ P := Derives.mono p (Set.singleton_subset_iff.mpr last)
  refine ⟨l.trans (le_csSup (bs.mono small) ⟨P,q,rfl⟩),?_,csSup_le' bd,Fair.next_band n r⟩
  exact csSup_le' (fun _ h => le_csSup bs (small h))

theorem jump (n r : ℕ) :
    woPTO aca₀ (upto (n+1) r) < woPTO strongBase {Sentence.scheme (n+1) (r+1)} := by
  have a := sandwich (n := n) (r := r) (Γ := upto (n+1) r) ⟨_,le_rfl,rfl⟩ Set.Subset.rfl
  have b := sandwich (n := n) (r := r+1) (Γ := {Sentence.scheme (n+1) (r+1)}) rfl
    (Set.singleton_subset_iff.mpr ⟨_,le_rfl,rfl⟩)
  exact (a.2.2.1.trans_lt a.2.2.2).trans_le b.1

theorem strict (n : ℕ) :
    StrictMono (fun r => woPTO aca₀ {Sentence.scheme (n+1) r}) ∧
    StrictMono (fun r => woPTO strongBase {Sentence.scheme (n+1) r}) ∧
    ∀ r, woPTO aca₀ (upto (n+1) r) < b (n+2) := by
  have t (r) := sandwich (n := n) (r := r) (Γ := {Sentence.scheme (n+1) r}) rfl
    (Set.singleton_subset_iff.mpr ⟨_,le_rfl,rfl⟩)
  have z (r) := ((t r).2.2.1.trans_lt (t r).2.2.2).trans_le (t (r+1)).1
  exact ⟨strictMono_nat_of_lt_succ (fun r => (z r).trans_le (t (r+1)).2.1),
    strictMono_nat_of_lt_succ (fun r => (t r).2.1.trans_lt (z r)),
    fun r => (jump n r).trans_le ((fixed_strong n).1 ⟨r+1,rfl⟩)⟩

/-- Even for the *whole* fixed scheme, every particular proof can be
moved to some singleton after increasing its ordinal and changing its
program. This is a comparison of spectra, not a derivation of one axiom
from another. -/
theorem replace_proof {n : ℕ} {P : Presentation} (p : Proven aca₀ (theoryAt (n+1)) P) :
    ∃ r Q, NoSearch Q.index ∧ Proven strongBase {Sentence.scheme (n+1) r} Q ∧
      P.otp < Q.otp := by
  obtain ⟨r,h⟩ := proof_bound pa_correct (fair_sat (n+1)) P p
  obtain ⟨Q,t,q,l⟩ := one_strong (n+1) (r+1)
  exact ⟨r+1,Q,t,q,(h.trans_lt (Fair.next_band n r)).trans_le l⟩

theorem finite_transfer {S : Type} {C : Calculus S} {G : Set S} {n : ℕ}
    (proofs : ∀ r, Nonempty (StrongInterpretation C G (n+1) r))
    {P : Presentation} (p : Proven aca₀ (theoryAt (n+1)) P) :
    ∃ Q, Proven C G Q ∧ P.otp < Q.otp := by
  obtain ⟨r,h⟩ := proof_bound pa_correct (fair_sat (n+1)) P p
  obtain ⟨I⟩ := proofs (r+1)
  obtain ⟨Q,q,l⟩ := I.witness
  exact ⟨Q,q,(h.trans_lt (Fair.next_band n r)).trans_le l⟩

#print axioms sandwich
#print axioms jump
#print axioms strict
#print axioms replace_proof
#print axioms finite_transfer
end OmegaY.PTO.Gap.Single
