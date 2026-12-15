import OneYTruth.BareGap.Attach

/-! Every proof of a well-order over the global endpoint yields a finite refutation in the one-coordinate guarded calculus. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open Aux


open Aux.Joint
variable {r : ℕ} {c : Packed.Codes r}

theorem step_refute (e : Packed.Represents c) {Q : Declared.Order}
    (pr : proves (plus (r+2)) Q) :
    Refute (stepTheory (Packed.program c)) (Aux.target Q.full) := by
  apply Aux.complete
  intro B t a
  letI := (lawful (forget t)).order
  have h := normalized t
  have p : Placed (r+2) (lawful (forget t)).norm.test (lawful (forget t)).norm.sets :=
    (Packed.fork h e).elim id HeadClock.Segment.Assembly.realize
  have v : (lawful (forget t)).norm.valid (F.numbers (inductionOn (indexOf Q.full.index))) := by
    intro f
    rw [Frame.challenge _ h.n,Frame.agreement _ h.n Q h.truth f]
    exact p.back pr
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) (((lawful (forget t)).valid _).mp v _)

theorem total_guarded {Q : Declared.Order} (pr : proves (plus (r+2)) Q) :
    ∃ S : Signature 0 (r+1) 3, Refute (stepTheory S) (Aux.target Q.full) := by
  obtain ⟨c,e⟩ := Packed.codes r
  exact ⟨_,step_refute e pr⟩

#print axioms total_guarded
end OmegaY.PTO.Gap.Thin.Bare
