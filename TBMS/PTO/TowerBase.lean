import TBMS.PTO.FairStagePR

namespace TBMS.PTO.Tower
noncomputable section

def rel : Nat → Nat → Nat → Prop
  | 0 => (· < ·)
  | n+1 => Fair.Lt (rel n)

theorem pr (n : Nat) : PrimrecRel (rel n) := by
  induction n with
  | zero => exact Primrec.nat_lt
  | succ n ih => exact Fair.Code.primrec ih

end
end TBMS.PTO.Tower
#print axioms TBMS.PTO.Tower.pr
