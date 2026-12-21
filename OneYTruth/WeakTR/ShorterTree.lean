import OneYTruth.WeakTR.ShorterLeg

/-! At a first-row payment the new suffix equals the suffix from one fewer copy after both are localized to their first gate. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Cold
variable (h : Hit s 0 k c)
include h

theorem short_ref (p : Option ℕ) (b : ℕ) :
    localRef (last s) (p.map (column h (b+1))) =
      localRef c (p.map (column h b)) := by
  cases p with
  | none => rfl
  | some x =>
    have e := cut_left h
    simp only [localRef,Option.map_some]
    rcases lt_or_ge x c with l|l
    · rw [fixed h l,fixed h l,if_pos (l.trans e),if_pos l]
    rw [move h l,move h l,Nat.succ_mul,if_neg (by omega),if_neg (by omega)]
    congr 1;omega

theorem short_start (N : ℕ) (r : i < k) :
    localRef (last s) (par (expand s (N+1)) i (last s)) =
      localRef c (par (expand s N) i c) := by
  have e := cut_left h
  have g : column h (0+1) c = last s := (next h 0).trans (col_zero h _)
  have p := short_seam h (Nat.succ_pos N) r
  rw [g] at p
  have k : par s i c = par (expand s N) i c := ((frozen s N).rows i).2 c e
  rw [p,← k]
  have t (j : ℕ) : localRef j (par s i j) = none := by
    cases w : par s i j with
    | none => rfl
    | some z => simp only [localRef,if_pos (bounded_parent w).1]
  have r : column h 0 = id := funext (col_zero h)
  rw [r,Option.map_id,id_eq,t,t]

theorem short_sign (v : c ≤ y) (w : y < (expand s N).values.length) :
    signatureAt (expand s (N+1)) (last s) (y+(last s-c)) =
      signatureAt (expand s N) c y := by
  obtain ⟨r,t⟩ := short_column h v w
  unfold signatureAt
  rw [r,t]
  refine congrArg (fun g => (ht (expand s N) y,top (expand s N) y,g)) ?_
  funext i
  by_cases e : y ≠ c ∨ k ≤ i
  · obtain ⟨p,b,k,l⟩ := short_leg h v w e
    rw [k,l,short_ref h]
  push Not at e
  obtain ⟨rfl,g⟩ := e
  rw [Nat.add_sub_of_le (cut_left h).le]
  exact short_start h N g

#print axioms short_sign
end Cold

end Seed

end OneY.WeakTR
