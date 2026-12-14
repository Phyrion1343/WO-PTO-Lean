import OneYTruth.Gap.Exact

/-!
# Positive dimensions and the convention on recursive presentations

The broad upper estimate applies to every actual recursive relation on a
recursive domain. The witnesses for cofinality have domain ℕ. Their very
indices are Boolean decision procedures with no unbounded search.
-/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

theorem primitive_witness (k r : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ proves (k+1) (Declared.ofFull P) ∧
      Ordinal.type (Fair.Lt k r) ≤ P.otp := by
  let h := Reduct.interpretation (scheme k r)
  obtain ⟨P,ns,p,l⟩ := Single.one_strong k r
  have transfer {φ} (d : Derives strongBase {Sentence.scheme k r} φ) :
      Derives outer (Defined.axioms true (k+1)) (h.tr φ) := by
    induction d with
    | base a => exact h.base _ a
    | hyp a => rw [Set.mem_singleton_iff.mp a]; exact h.reflection
    | rule a _ ih => exact h.rule a ih
  exact ⟨P,ns,(proves_iff _ _).mpr (Declared.accepts P (h.wo P ns (transfer p))),l⟩

def selected (allow : Presentation → Prop) (i : ℕ) : Set Ordinal.{0} :=
  {α | ∃ P : Presentation, allow P ∧ proves i (Declared.ofFull P) ∧ P.otp = α}

noncomputable def programPTO (allow : Presentation → Prop) (i : ℕ) :=
  sSup (selected allow i)

theorem program_le (allow : Presentation → Prop) (i : ℕ) : programPTO allow i ≤ pto i := by
  apply csSup_le'
  rintro _ ⟨P,_,h,rfl⟩
  exact (Declared.full_le P).trans (rank_le h)

theorem program_sup (allow : Presentation → Prop)
    (includes : ∀ P : Presentation, NoSearch P.index → allow P) :
    (⨆ i, programPTO allow i) = omegaType := by
  apply le_antisymm
  · exact ciSup_le fun i => (program_le allow i).trans (strict_upper i).le
  apply (seeds_cofinal 1).2
  rintro _ ⟨k,rfl⟩
  apply le_trans _ (le_ciSup Ordinal.bddAbove_of_small (k+1))
  apply (fixed_fair_lub k).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨P,e,h,l⟩ := primitive_witness k r
  have b : BddAbove (selected allow (k+1)) := by
    refine ⟨pto (k+1),?_⟩
    rintro _ ⟨Q,_,q,rfl⟩
    exact (Declared.full_le Q).trans (rank_le q)
  exact l.trans (le_csSup b ⟨P,includes P e,h,rfl⟩)

theorem total_sup : (⨆ i, programPTO (fun _ => True) i) = omegaType :=
  program_sup _ (fun _ _ => trivial)

theorem primitive_sup :
    (⨆ i, programPTO (fun P => NoSearch P.index) i) = omegaType :=
  program_sup _ (fun _ h => h)

/-- At a positive external dimension k the index in the original file is k−1. -/
noncomputable def G (k : ℕ) (_ : 0 < k) := pto (k-1)

theorem positive_sup : (⨆ k : {k : ℕ // 0 < k}, G k.val k.property) = omegaType := by
  apply le_antisymm
  · exact ciSup_le fun k => (strict_upper _).le
  rw [← sup_eq_omega]
  apply ciSup_le
  intro i
  exact le_ciSup Ordinal.bddAbove_of_small (⟨i+1,Nat.succ_pos i⟩ : {k : ℕ // 0 < k})

theorem dimension_bounds (k : ℕ) (p : 0 < k) :
    G k p ≤ b (k+2) ∧ G k p < omegaType := by
  obtain _|k := k
  · omega
  exact ⟨upper k,strict_upper k⟩

theorem one_y_le_G3 : Ordinal.type OneY.Numeric.GeneratedLt ≤ G 3 (by decide) :=
  rank_calibration.2 ▸ seed_le 1

theorem G1_lt_omega : G 1 (by decide) < omegaType := strict_upper 0

#print axioms primitive_witness
#print axioms total_sup
#print axioms primitive_sup
#print axioms positive_sup
#print axioms dimension_bounds
#print axioms one_y_le_G3
#print axioms G1_lt_omega
end OmegaY.PTO.Gap.Original
