import OneYTruth.WeakTR.InternalFunction

/-! Pass to indices of valid histories inside a possibly nonstandard arithmetic. Distinct histories need not have different states. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

noncomputable def stepIndex (m : ℕ) :=
  (standard_names (Child m) (PrimrecPred.computablePred (child_pr m)).to_re).choose

theorem step_std (m : ℕ) : standard (stepIndex m) = Child m :=
  (standard_names (Child m) (PrimrecPred.computablePred (child_pr m)).to_re).choose_spec

noncomputable def seqNo (m : ℕ) := build h (state_pr m)
noncomputable def baseNo := build h (Primrec.const (0:ℕ) : Primrec (fun _ : ℕ => (0:ℕ)))

include h

theorem child_sound (m : ℕ) :
    ∀ x y, B.test (stepIndex m) x y → B.test moveIndex ((seqNo h m).app x) ((seqNo h m).app y) := by
  apply Fn.link h
  rw [step_std,standard_move]
  exact fun _ _ p => (machine m).sound p

theorem child_complete (m : ℕ) (x y : N) (t : B.test moveIndex ((seqNo h m).app x) y) :
    ∃ z, B.test (stepIndex m) x z ∧ (seqNo h m).app z = y := by
  let a := seqNo h m
  have k := (h.transfer (fun _ => False)).truth
    (all' 0 (all' 1 (all' 2 (arr (.rel a.index 0 1) (arr (.rel moveIndex 1 2)
      (.ex 3 ((Fml.rel (stepIndex m) 0 3).and (.rel a.index 3 2))))))))
    (by simp [all',arr,Fml.Pure])
    (by
      simp [real_all,real_arr,Real,a.correct,step_std,standard_move]
      intro p q r e
      subst q
      exact fun k => (machine m).complete _ _ k)
    (fun _ => Classical.arbitrary N)
  simp [real_all,real_arr,Real,a.interp] at k
  exact k x _ y rfl t

theorem start_seq (m : ℕ) (x y : N) (t : B.test (initIndex m) x y) :
    (seqNo h m).app ((baseNo h).app x) = y := by
  let a := seqNo h m
  let b := baseNo h
  have k := (h.transfer (fun _ => False)).truth
    (all' 0 (all' 1 (all' 2 (arr (.rel b.index 0 1)
      (arr (.rel (initIndex m) 0 2) (.rel a.index 1 2))))))
    (by simp [all',arr,Fml.Pure])
    (by
      simp [real_all,real_arr,Real,b.correct,a.correct,standard_init]
      intros
      rfl)
    (fun _ => Classical.arbitrary N)
  simp [real_all,real_arr,Real,a.interp,b.interp] at k
  exact k x _ y rfl t

#print axioms child_complete
#print axioms start_seq

end Internal
end Script

end OneY.WeakTR
