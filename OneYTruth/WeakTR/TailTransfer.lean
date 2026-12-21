import OneYTruth.WeakTR.TailNames

/-! Steps which stay in an active suffix include every pure deletion, even if the true root is outside. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

open Seed
variable (A : Source.Numbers B)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

noncomputable def plusNo := build₂ h Primrec.nat_add
noncomputable def plus (h : ModelOf numberTruth B.test B.sets) (A : Source.Numbers B) :=
  (plusNo h).eval A

theorem withinCut_pr (m : ℕ) : PrimrecRel (withinCut m) := by
  have i := @Primrec.fst ℕ ℕ _ _
  have w := (width_pr m).comp i
  exact (Primrec.nat_lt.comp (Primrec.const 0) w).and
    ((Primrec.eq.comp (atPar_pr m i (Primrec.const 0)
      (Primrec.nat_sub.comp w (Primrec.const 1))) (Primrec.const none)).not.and
        (Primrec.nat_le.comp Primrec.snd ((rootCol_pr m).comp i)))

noncomputable def withinIndex (m : ℕ) :=
  (standard_names _ (PrimrecPred.computablePred (withinCut_pr m)).to_re).choose
theorem within_std (m : ℕ) : standard (withinIndex m) = withinCut m :=
  (standard_names _ (PrimrecPred.computablePred (withinCut_pr m)).to_re).choose_spec

def InnerStep (h : ModelOf numberTruth B.test B.sets) (A : Source.Numbers B)
    (m : ℕ) (i j u : N) :=
  B.test lessIndex u ((widthNo h m).app i) ∧
    (A.raw.S ((widthNo h m).app j) = (widthNo h m).app i ∨ B.test (withinIndex m) i u)

theorem erase_eq {a n : ℕ} {s : ZeroY.Expr} (d : Ground s) (v : a < s.values.length)
    (l : (expand s n).values.length+1 = s.values.length) : expand s n = expand s 0 := by
  rcases d.toShape.classify (List.length_pos_iff.mp (by omega)) with
    g|⟨_,c,p,_⟩|⟨c,_,_,p⟩|⟨c,_,_,_,p⟩
  · apply ZeroY.Expr.ext
    change expandValues _ _ _ = expandValues _ _ _
    rw [expandValues_of_no_parent _ _ _ g,expandValues_of_no_parent _ _ _ g]
  · have t := left_of_hit p
    rw [p.width] at l
    have e : n * (last s - c) = 0 := by unfold last at *;omega
    rw [(Nat.mul_eq_zero.mp e).resolve_right (by omega)]
  · have t := p.lt
    rw [p.hit.width] at l
    have e : n * (last s - c) = 0 := by unfold last at *;omega
    rw [(Nat.mul_eq_zero.mp e).resolve_right (by omega)]
  have t := left_of_hit p
  rw [p.width] at l
  have e : n * (last s - c) = 0 := by unfold last at *;omega
  rw [(Nat.mul_eq_zero.mp e).resolve_right (by omega)]

#print axioms within_std
#print axioms erase_eq

end Internal
end Script

end OneY.WeakTR
