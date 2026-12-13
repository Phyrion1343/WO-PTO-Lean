import OneYTruth.PairPTO.Full
import Mathlib.SetTheory.Ordinal.Rank

/-! The actual relation on tables. No quotient by a choice of script or rank. -/
namespace OneY.PairPTO
open Numeric Ordinal

def R (s : Nat) (a b : Nat × Scores) : Prop := Scores.Round s b.1 b.2 a.1 a.2

def start (n : Nat) : Nat × Scores := (n, Scores.initial)

noncomputable def roundRank {s : Nat} (hs : 0 < s) (n : Nat) : Ordinal.{0} :=
  (show Acc (R s) (start n) from round_accessible hs n).rank

theorem rank_le_port {s : Nat} (hs : 0 < s)
    {b : Nat × Scores} {t : GeneratedExpr} {f : Nat → Nat}
    (a : Acc (R s) b) (p : Native.Port s 2 b.1 b.2 f t.val) :
    a.rank ≤ rho t := by
  induction a generalizing t f with
  | intro b _ ih =>
    rw [Acc.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨c,step⟩
    obtain ⟨g,w,lt,rep⟩ := Native.port_run hs (Nat.le_refl 2) p step
    obtain ⟨k,path⟩ := t.property
    let v : GeneratedExpr := ⟨w,k,path.trans (path_of_strictDescent lt)⟩
    exact Order.succ_le_iff.mpr (lt_of_le_of_lt (ih c step (t := v) rep)
      ((rho_lt_iff v t).mpr lt))

theorem roundRank_lt {s : Nat} (hs : 0 < s) (n : Nat) :
    roundRank hs n < seedRank (s+1) := by
  obtain ⟨t,lt,h⟩ := Native.Port.start hs (Nat.le_refl 2) n
  let a : GeneratedExpr := ⟨t,s+1,path_of_strictDescent lt⟩
  exact lt_of_le_of_lt (rank_le_port hs (b := start n) (t := a) (round_accessible hs n) h)
    ((rho_lt_iff a (seedWord (s+1))).mpr lt)

theorem roundRank_strict {s : Nat} (hs : 0 < s) : StrictMono (roundRank hs) := by
  intro n m nm
  have step : R s (start n) (start m) := ⟨_,_,_,.refl,nm,rfl⟩
  unfold roundRank
  exact Acc.rank_lt_of_rel (show Acc (R s) (start m) from round_accessible hs m) step

end OneY.PairPTO
#print axioms OneY.PairPTO.roundRank_lt
