import OneYTruth.ACA.RawDescent
import OneYTruth.ACA.GuardKBPath

/-! Guarded descent reduction. A total standard witness for the guard
gives the external type bound. In a number model a path through the
guarded tree must itself supply the missing witness, so no assertion
of transfer of guard witnesses or of true arithmetic is needed. -/
namespace OneY.PairPTO.ACA.Raw
open Calibration Geo

variable (A : Presentation) {P : Pred}

theorem compare_ti (hA : NoSearch A.index) (p : PRPred P)
    {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (sound : guarded P R → TI R.M (W (indexOf A.index))) :
    TI R.M (compare A P R) :=
  GuardKB.of_noPath (admissible R (active_pr A hA p)) (len_fn R)
    (fun u v => digit_fn R u v) (compare_no_path A R sound)

theorem standard_wellorder (hA : NoSearch A.index) (p : PRPred P) :
    IsWellOrder Nat (compare A P RawModel.standardModel) := by
  let R := RawModel.standardModel
  have ti : TI R.M (compare A P R) := compare_ti A hA p R (fun _ => by
    rw [standard_order]
    exact fun _ _ step i => A.wo.wf.induction i step)
  letI : IsStrictTotalOrder Nat (compare A P R) := GuardKB.strict _ _ _
  exact {wf := ⟨ti (Acc (compare A P R)) trivial Acc.intro⟩}

theorem bridge (hA : NoSearch A.index) (p : PRPred P)
    (full : ∃ g : Nat → Nat, ∀ x, (∀ i, i < len RawModel.standardModel x →
      RawModel.standardModel.right (digit RawModel.standardModel x i) = g i) →
      P RawModel.standardModel x) :
    ∃ T : Presentation, A.otp ≤ T.otp ∧
      ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W),
        ((∃ g, Fn R.M g ∧ ∀ k, ∃ x, P R x ∧ k ≤ len R x ∧
          ∀ i, i < k → R.right (digit R x i) = g i) → TI R.M (W (indexOf A.index))) →
        TI R.M (W (indexOf T.index)) := by
  obtain ⟨c,_,run,spec⟩ := compare_code A hA p
  let R := RawModel.standardModel
  letI : IsWellOrder Nat (GuardKB.Lt (active A P R) (len R) (digit R)) :=
    standard_wellorder A hA p
  let T : Presentation := ⟨c,compare A P R,run,inferInstanceAs
    (IsWellOrder Nat (GuardKB.Lt (active A P R) (len R) (digit R)))⟩
  refine ⟨T,GuardKB.type_lower A _ _ _ (compare_contains A full),?_⟩
  intro N _ _ W M imp
  change TI M.M (W (indexOf c))
  rw [spec M]
  exact compare_ti A hA p M imp

end OneY.PairPTO.ACA.Raw

#print axioms OneY.PairPTO.ACA.Raw.bridge
