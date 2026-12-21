import OneYTruth.WeakTR.RaisedMap

/-! The skipped row is the old floor. Above it the new reference is exactly a translation of the original one. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def skipRow (H i : ℕ) := if i < H then i else i+1

theorem skip_source (H b i : ℕ) :
    sourceRow H (b+1) (skipRow H i) = sourceRow H b i := by
  unfold sourceRow skipRow
  split_ifs <;> omega

theorem local_self (s : ZeroY.Expr) (a i : ℕ) :
    localRef a (par s i a) = none := by
  cases e : par s i a with
  | none => rfl
  | some y => simp only [localRef,if_pos (bounded_parent e).1]

namespace Hot
variable (d : Hot s c H p)
include d

theorem paired_legs (u : Option ℕ) (b : ℕ) :
    localRef (last s) (u.map (d.atCol (b+1))) = localRef c (u.map (d.atCol b)) := by
  cases u with
  | none => rfl
  | some x =>
    have t := d.lt
    simp only [Option.map_some,localRef]
    rcases lt_or_ge x c with v|v
    · have e (k) : d.atCol k x = x := (cut d.hit).parentCopy_good k v
      rw [e,e,if_pos v,if_pos (v.trans t)]
    rw [d.farther v,d.shift _ v,if_neg (by omega),if_neg (by omega)]
    congr 1
    omega

theorem paired_inside (v : x < last s) (l : b ≤ N) (q : d.ctx.InCone x) (i : ℕ) :
    localRef (last s) (par (expand s (N+1)) (skipRow H i) (d.atCol (b+1) x)) =
      localRef c (par (expand s N) i (d.atCol b x)) := by
  have l' := Nat.succ_le_succ l
  rcases d.cone_iff.mp q with rfl|t
  · cases b with
    | zero =>
      have w : d.atCol 1 x = last s := by
        have t := d.lt
        rw [d.shift _ le_rfl,Nat.one_mul]
        omega
      rw [w,show d.atCol 0 x = x from d.root_zero,local_self,local_self]
    | succ b =>
      rw [d.seam_row l',d.seam_row l,skip_source,d.paired_legs]
  rw [d.reference_row l' t.lt v.le (fun e => (v.ne e).elim) q,
    d.reference_row l t.lt v.le (fun e => (v.ne e).elim) q,skip_source,d.paired_legs]

theorem paired_outside (v : x < last s) (l : b ≤ N) (q : ¬d.ctx.InCone x) (i : ℕ) :
    localRef (last s) (par (expand s (N+1)) i (d.atCol (b+1) x)) =
      localRef c (par (expand s N) i (d.atCol b x)) := by
  rw [d.side_row (Nat.succ_le_succ l) v q,d.side_row l v q,d.paired_legs]

#print axioms paired_inside
#print axioms paired_outside
end Hot

end Seed

end OneY.WeakTR
