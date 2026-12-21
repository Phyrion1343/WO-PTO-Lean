import OneYTruth.WeakTR.SuffixColumns

/-! A reference external to the suffix stays external under an internal copy. Internal references commute with translation of the copy. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ}

theorem local_push (h : Hit s K k c) (l : a ≤ c) (j : ℕ) (p : Option ℕ) :
    localRef a (p.map (column h j)) =
      (localRef a p).map (fun z => column h j (z+a)-a) := by
  cases p with
  | none => rfl
  | some x =>
    have t := col_bound h l j x
    simp only [Option.map_some,localRef]
    rcases lt_or_ge x a with v|v
    · rw [if_pos v,if_pos (lt_of_not_ge (mt t.mp v.not_ge))]
      rfl
    rw [if_neg v.not_gt,if_neg (t.mpr v).not_gt,Option.map_some,Nat.sub_add_cancel v]

theorem SameTail.relocate (p₀ : SameTail s u a b)
    (h : Hit s K k c) (q : Hit u K k (c+b)) (l : a ≤ c)
    (j i : ℕ) (v : a ≤ y) (w : y < s.values.length) :
    localRef (a+b) ((par u i (y+b)).map (column q j)) =
      localRef a ((par s i y).map (column h j)) := by
  have e : localRef (a+b) (par u i (y+b)) = localRef a (par s i y) :=
    congrArg (fun z => z.2.2 i) (p₀.sign y v w)
  rw [local_push q (Nat.add_le_add_right l b),local_push h l,e]
  have d : (fun z => column q j (z+(a+b))-(a+b)) =
      (fun z => column h j (z+a)-a) := by
    funext z
    rw [← Nat.add_assoc,p₀.column_eq h q l,Nat.add_sub_add_right]
  rw [d]

#print axioms SameTail.relocate

end Seed

end OneY.WeakTR
