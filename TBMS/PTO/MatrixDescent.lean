import TBMS.PTO.MatrixMeasure
import TBMS.PTO.TowerClosure

/-! Generated BMS arrays, ordered by actual nonempty expansion descent.
No comparison with a Y-sequence notation is needed. -/
namespace TBMS.PTO.Matrix
open YesMetaZFC.BMS StabilityFrame RepresentationDescentSystem Ordinal
noncomputable section

variable {X : Type} [LinearOrder X] [WellFoundedLT X]
    (W : Static (· < ·) ((· < ·) : X → X → Prop))
    {A B : GeneratedArray} {a : X}

include W in
theorem ordered : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := by
    have small : WellFounded GeneratedStep :=
      ⟨fun A => InvImage.accessible Subtype.val (W.accessible_generated A.property)⟩
    exact small.transGen
  trichotomous x y n m := by
    obtain ⟨i,xp⟩ := generated_iff_seed_path.mp x.property
    obtain ⟨j,yp⟩ := generated_iff_seed_path.mp y.property
    have same := W.accessible_measured (W.measure_seed (max i j))
    have p := expansionPath_endpoints_comparable_of_accessible same
      ((expansionPath_validSeed_of_le (Nat.le_max_left _ _)).trans xp)
      ((expansionPath_validSeed_of_le (Nat.le_max_right _ _)).trans yp)
    rcases p with eq|l|l
    · exact Subtype.ext eq
    · exact (n (generatedStrictDescent_of_strictDescent y.property l)).elim
    · exact (m (generatedStrictDescent_of_strictDescent x.property l)).elim

theorem decreases (p : W.measured A.val a) (h : GeneratedStrictDescent B A) :
    ∃ b, b < a ∧ W.measured B.val b := by
  induction h generalizing a with
  | single l => exact W.measure_step p l
  | tail _ l ih =>
    obtain ⟨b,lt,q⟩ := W.measure_step p l
    obtain ⟨c,lt',r⟩ := ih q
    exact ⟨c,lt'.trans lt,r⟩

theorem measured_rank [IsWellOrder GeneratedArray GeneratedStrictDescent]
    (p : W.measured A.val a) :
    typein GeneratedStrictDescent A ≤ typein ((· < ·) : X → X → Prop) a := by
  induction A using (IsWellFounded.wf (r:=GeneratedStrictDescent)).induction generalizing a with
  | h A ih =>
    apply le_of_forall_lt
    intro b l
    obtain ⟨B,rfl⟩ := typein_surj GeneratedStrictDescent (l.trans (typein_lt_type _ _))
    have BA := (typein_lt_typein _).mp l
    obtain ⟨c,ca,q⟩ := decreases W p BA
    exact (ih B BA q).trans_lt ((typein_lt_typein _).mpr ca)

include W in
theorem bound [IsWellOrder GeneratedArray GeneratedStrictDescent] :
    type GeneratedStrictDescent ≤ typeLT X := by
  apply le_of_forall_lt
  intro a l
  obtain ⟨A,rfl⟩ := typein_surj GeneratedStrictDescent l
  obtain ⟨b,_,p⟩ := W.measured_generated A.property
  exact (measured_rank W p).trans_lt (typein_lt_type _ _)

theorem compare {Y : Type} {R : Y → Y → Prop} [w : IsWellOrder Y R]
    (s : Static (· < ·) R) :
    ∃ o : IsWellOrder GeneratedArray GeneratedStrictDescent,
      @Ordinal.type _ _ o ≤ type R := by
  letI := IsWellOrder.linearOrder R
  letI : WellFoundedLT Y := ⟨w.wf⟩
  letI o := ordered s
  exact ⟨o,bound s⟩

theorem actual :
    ∃ o : IsWellOrder GeneratedArray GeneratedStrictDescent,
      @Ordinal.type _ _ o ≤ Tower.rank 1 := by
  letI : IsWellOrder Nat (Fair.Lt (· < ·)) := Tower.wo 1
  exact compare (Fair.witness (· < ·))

instance wo : IsWellOrder GeneratedArray GeneratedStrictDescent := actual.choose

theorem bms_bound : type GeneratedStrictDescent ≤ Tower.rank 1 := actual.choose_spec

theorem bms_lt : type GeneratedStrictDescent < Tower.delta := bms_bound.trans_lt (Tower.below 1)

end
end TBMS.PTO.Matrix
#print axioms TBMS.PTO.Matrix.wo
#print axioms TBMS.PTO.Matrix.bms_lt
