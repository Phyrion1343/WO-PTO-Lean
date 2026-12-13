import OneYTruth.PairPTO.Rank
import OneY.PairPTO.BackStep

/-! Lower comparison, factoring out only the finite paid-block computation. -/
namespace OneY.PairPTO
open Numeric Native Ordinal

variable {s : Nat}

theorem rank_ge_native (pay : Pays s) {t : GeneratedExpr} {D : Scores}
    (a : Acc (R s) (t.val.values.length,D)) (sh : Shallow s t.val) (rd : Reads s t.val D) :
    rho t ≤ a.rank := by
  induction t using generatedOrder.wf.induction generalizing D with
  | h t ih =>
    apply le_of_forall_lt
    intro o ho
    obtain ⟨v,rfl,d⟩ := below_rho ho
    rcases (path_of_strictDescent d).eq_or_first_step with eq|⟨w,step,path⟩
    · exact ((ne_of_lt ho) (congrArg rho (Subtype.ext eq))).elim
    obtain ⟨k,hk⟩ := t.property
    let b : GeneratedExpr := ⟨w,k,hk.trans (path_of_strictDescent (.single step))⟩
    obtain ⟨F,q,g,l⟩ := round_of_step pay sh rd step
    have rel : R s (w.values.length,F) (t.val.values.length,D) := q
    have lt : GeneratedLt b t := (generated_exprLt_iff
      OneYTruth.WellOrdering.expansion_wellFounded b t).mpr (.single step)
    exact lt_of_le_of_lt ((rho_le_of_path v b path).trans (ih b lt (a.inv rel) l g))
      (a.rank_lt_of_rel rel)

def powerWord (s N : Nat) : GeneratedExpr :=
  ⟨power s N,s+1,ExpansionPath.single _ N⟩

theorem power_le_round (pay : Pays s) (hs : 0 < s) (N : Nat) :
    rho (powerWord s N) ≤ roundRank hs (N+1) := by
  have aux : ∀ n, n = N+1 → ∀ a : Acc (R s) (n,Scores.initial),
      a.rank = roundRank hs (N+1) := by
    rintro _ rfl _
    rfl
  let a : Acc (R s) ((powerWord s N).val.values.length,Scores.initial) :=
    round_accessible hs _
  exact (rank_ge_native pay (t := powerWord s N) a (power_shallow s N)
    (reads_power s N)).trans_eq (aux _ (power_length s N) a)

theorem rank_cofinal (pay : Pays s) (hs : 0 < s) :
    IsLUB (Set.range (roundRank hs)) (seedRank (s+1)) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (roundRank_lt hs n).le
  · intro γ upper
    apply le_of_forall_lt
    intro o ho
    obtain ⟨v,rfl,d⟩ := below_rho (s := seedWord (s+1)) ho
    rcases (path_of_strictDescent d).eq_or_first_step with eq|⟨w,step,path⟩
    · exact ((ne_of_lt ho) (congrArg rho (Subtype.ext eq))).elim
    obtain ⟨_,N,rfl⟩ := step_iff_nonempty.mp step
    have h := (rho_le_of_path v (powerWord s N) path).trans (power_le_round pay hs N)
    exact lt_of_le_of_lt h (lt_of_lt_of_le (roundRank_strict hs (Nat.lt_succ_self _))
      (upper ⟨_,rfl⟩))

end OneY.PairPTO
