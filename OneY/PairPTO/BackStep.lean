import OneY.PairPTO.Shallow
import OneY.PairPTO.Guard

/-! Reduction of the geometric lower comparison to the paid blocks. -/
namespace OneY.PairPTO.Native
open Numeric

def Reads (s : Nat) (t : ZeroY.Expr) (D : Scores) : Prop :=
  PrefixEq s t.values.length D (scores (word t))

def Pays (s : Nat) : Prop :=
  ∀ {x c k j : Nat} {t : ZeroY.Expr} {D : Scores}, Reads s t D →
    t.values.length = x+1 → BadAt (word t) k j x c →
    findBadRoot t.values t.legal x = some ⟨k,j,c⟩ → k < s →
    ∀ N, ∃ E, Scores.Round s t.values.length D (expand t N).values.length E ∧ Reads s (expand t N) E

variable {s : Nat} {t v : ZeroY.Expr} {D : Scores}

theorem reads_power (s N : Nat) : Reads s (power s N) Scores.initial := by
  intro i p y hi py hy
  rw [power_length] at hy
  exact (power_score hi py (Nat.le_of_lt_succ hy)).symm

theorem round_of_step (pay : Pays s) (sh : Shallow s t)
    (rd : Reads s t D) (h : Step v t) :
    ∃ E, Scores.Round s t.values.length D v.values.length E ∧ Reads s v E ∧ Shallow s v := by
  obtain ⟨ne,N,rfl⟩ := step_iff_nonempty.mp h
  let x := t.values.length - 1
  have pos := List.length_pos_iff.mpr ne
  have len : t.values.length = x+1 := by unfold x; omega
  cases e : findBadRoot t.values t.legal x with
  | none =>
    have del : (expand t N).values = t.values.take x :=
      expandValues_of_no_parent _ _ N ((findBadRoot_none_iff _ _ _).mp e)
    have l : (expand t N).values.length = x := by
      rw [del,List.length_take,Nat.min_eq_left (by omega)]
    refine ⟨D,⟨_,_,_,.refl,by omega,rfl⟩,?_,sh.expand N⟩
    intro i p y hi py hy
    rw [l] at hy
    have pre : (word (expand t N)).row.AgreesBelow (word t).row x :=
      word_agrees (fun j hj => by rw [del,List.getElem?_take_of_lt hj])
    exact (rd hi py (by omega)).trans (score_agrees pre hy i).symm
  | some z =>
    obtain ⟨k,j,c⟩ := z
    have b : BadAt (word t) k j x c := (findBadRoot_sound _ _ _ e).2
    obtain ⟨E,hE,g⟩ := pay rd len b e (sh.bound (by omega) b) N
    exact ⟨E,hE,g,sh.expand N⟩

end OneY.PairPTO.Native
