import OneYTruth.ACA.RawKB

/-! Admissibility of uniformly primitive recursive tests. -/
namespace OneY.PairPTO.ACA.Raw
open Calibration Geo
open Nat.Partrec (Code)

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}

theorem pr_ad {P : Pred} (h : PRPred P) (R : RawModel W) : Ad R.M (P R) := by
  obtain ⟨c,_,v⟩ := h
  exact (show Ad R.M (fun x => R.run c x R.one) from
    R.run_def c R.M.idFn (R.M.K R.one)).of_eq (v R)

end OneY.PairPTO.ACA.Raw
#print axioms OneY.PairPTO.ACA.Raw.pr_ad

