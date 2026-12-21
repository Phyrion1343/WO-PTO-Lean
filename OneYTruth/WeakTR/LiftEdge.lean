import OneYTruth.WeakTR.LiftStart

/-! Row translation is strictly increasing and compatible along every ancestor edge which reaches that row. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem level_lt (s u : ZeroY.Expr) (b H x : ℕ) :
    StrictMono (levelAt s u b H x) := by
  intro i j l
  unfold levelAt skipRow
  split_ifs <;> omega

theorem level_low (s u : ZeroY.Expr) (b x : ℕ) (l : i < H) :
    levelAt s u b H x i = i := by
  simp [levelAt,skipRow,l]

theorem match_some {p : Option ℕ} (l : a ≤ y) :
    localRef a p = some (y-a) ↔ p = some y := by
  cases p with
  | none => simp [localRef]
  | some x =>
    by_cases e : x < a
    · simp [localRef,e,(e.trans_le l).ne]
    simp only [localRef,if_neg e,Option.some.injEq]
    exact ⟨fun r => by omega,fun r => by rw [r]⟩

namespace LiftTail
variable (d : LiftTail s u a b H)
include d

theorem end_eq (v : last s < s.values.length) : last u = last s+b := by
  have := d.size
  unfold last at *
  omega

theorem height (l : a ≤ x) (v : x < s.values.length) :
    ht u (x+b) = levelAt s u b H x (ht s x) := by
  rcases d.rise x l v with e|⟨t,e⟩
  · simp [levelAt,e]
  simp [levelAt,e,skipRow,t.not_gt]

theorem owner (l : a ≤ x) (v : y < s.values.length) (w : anc s i x y)
    (r : j ≤ i) : levelAt s u b H x j = levelAt s u b H y j := by
  rcases lt_or_ge j H with t|t
  · rw [level_low _ _ _ _ t,level_low _ _ _ _ t]
  unfold levelAt
  have k := d.uniform x y l v (down w (t.trans r))
  unfold marked at k
  simp only [k]

theorem leg (l : a ≤ x) (w : a ≤ y) (v : y < s.values.length) (i : ℕ) :
    par u (levelAt s u b H y i) (y+b) = some (x+b) ↔ par s i y = some x := by
  rw [← match_some (Nat.add_le_add_right l b),← match_some l,d.parent y w v,Nat.add_sub_add_right]

theorem push (l : a ≤ x) (v : y < s.values.length) (w : anc s i x y) :
    anc u (levelAt s u b H y i) (x+b) (y+b) := by
  induction w with
  | direct e =>
    have t := (show anc s i _ _ from .direct e).lt
    exact .direct ((d.leg l (l.trans t.le) v i).mpr e)
  | step q e ih =>
    have t := (show anc s i _ _ from .direct e)
    have k := l.trans q.lt.le
    rw [← d.owner k v t le_rfl]
    apply ParentForest.Ancestor.step (ih (t.lt.trans v))
    rw [d.owner k v t le_rfl]
    exact (d.leg k (k.trans t.lt.le) v i).mpr e

#print axioms push
end LiftTail

end Seed

end OneY.WeakTR
