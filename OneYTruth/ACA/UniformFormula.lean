import OneYTruth.ACA.UniformSymbols
import OneYTruth.ACA.Schemes

namespace OneY.PairPTO.ACA.Second
open Formula

namespace Uniform
noncomputable def symbols (r : Nat) : Nat → Nat
  | 2 => lessIndex
  | 3 => uniformLeft
  | 4 => uniformRight
  | 5 => uniformFetch
  | 6 => uniformLayer r
  | _ => 0

def coded (X x y : Nat) : Formula :=
  .ex 30 (.and (.rel uniformLeft 30 x) (.and (.rel uniformRight 30 y) (.mem 30 X)))

noncomputable def copy (r : Nat) : Fml → Formula
  | .eq x y => .eq x y
  | .rel i x y => if i < 2 then coded i x y else .rel (symbols r i) x y
  | .pred x => .eq x x
  | .neg p => .neg (copy r p)
  | .and p q => .and (copy r p) (copy r q)
  | .ex x p => .ex x (copy r p)

def wellFounded : Formula :=
  allSet 2 (.imp
    (all 0 (.imp (all 1 (.imp (coded 0 1 0) (.mem 1 2))) (.mem 0 2)))
    (all 0 (.mem 0 2)))

end Uniform

noncomputable def uniformF (n : Nat) : Formula :=
  .exSet 0 (.exSet 1 (.and (Uniform.copy (n+1) PairClause.body) Uniform.wellFounded))
noncomputable def uniformG (n : Nat) : Formula :=
  noLiveSet (uniformStart (n+1)) (uniformRound (n+1))

end OneY.PairPTO.ACA.Second
