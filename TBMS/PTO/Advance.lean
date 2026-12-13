import TBMS.PTO.Carry
import TBMS.PTO.Ready
import TBMS.PTO.FairCofinal

namespace TBMS.PTO.Fair
open Native Bands Geometry Relation Ordinal
noncomputable section

theorem advance {L : Nat → Nat → Prop} [IsWellOrder Nat L] {M : HeightModel}
    (adm : Admissible M) {s : Stage L} {x : Expr} {m N : Nat}
    (d : s.Move) (h : Prepared M s m (N+1) x) :
    ∃ y, TransGen FiniteStep y x ∧ Prepared M d.result (old d.c d.u m) N y := by
  obtain ⟨f,t,T,len,stock⟩ := h
  let z := t+N+2
  have tz : t < z := by unfold z; omega
  have size : x.columns.length = z+1 := by unfold z; omega
  have low : PTO.Edge M x 0 (f d.u) z :=
    (T.floor d.un (show 0 ≤ 1 by decide)).trans (stock le_rfl tz (by omega))
  obtain ⟨y,P⟩ := split_columns adm T.dom size (zero_lt_one.trans (row_one _))
    (T.facts d.ok.2.2) low
  change Copied M x y (f d.c) (f d.u) z (row L d.q) at P
  refine ⟨y,P.path,_,_,carry_mark d T tz P,?_,?_⟩
  · have cut := T.bound (d.cu.trans d.un)
    rw [P.size,old_ge (by omega)]
    unfold z
    omega
  · intro a b ta ab l
    have cut := T.bound (d.cu.trans d.un)
    rw [old_ge (by omega)] at ta
    rw [P.size] at l
    have sub (j : Nat) (tj : t+(z-f d.c) ≤ j) :
        old (f d.c) z (j-(z-f d.c)) = j := by
      rw [old_ge (by omega)]
      omega
    have e := P.right (d:=b-(z-f d.c)) (by omega)
      (stock (a:=a-(z-f d.c)) (by omega) (by omega) (by omega))
    rwa [sub a ta,sub b (by omega)] at e

theorem simulate (k : Nat) (L : Nat → Nat → Prop) [IsWellOrder Nat L]
    (l : 2 + type L < stage k) : Nonempty (Simulation L (Native.tower (k+1))) := by
  obtain ⟨M,adm,ha,eq⟩ := carrier k
  refine ⟨⟨Ready M,Prepared M,?_,?_,?_,?_⟩⟩
  · exact first adm ha (tower_regular k) (l.trans_eq eq.symm)
  · exact fun h => supply adm h
  · exact fun d h => advance adm d h
  · exact fun h lt => renew adm h lt

theorem native_lower : Tower.delta ≤ tbmsType := lower simulate

end
end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.native_lower
