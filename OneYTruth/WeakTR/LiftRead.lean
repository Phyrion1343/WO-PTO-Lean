import OneYTruth.WeakTR.LiftRegion

/-! Inserting a contour row commutes with translating a subsequent lifting operation exactly when the lifted floor lies above the hidden cut. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

variable {L M : ℕ}

omit d in
theorem skip_read (e : H ≤ L) (i j : ℕ) :
    sourceRow (L+1) j (skipRow H i) = skipRow H (sourceRow L j i) := by
  unfold sourceRow skipRow
  split_ifs <;> omega

theorem source (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : y < s.values.length) (w : h.ctx.InCone y) (i j : ℕ) :
    sourceRow M j (levelAt s u b H y i) =
      levelAt s u b H y (sourceRow L j i) := by
  have f := d.region h l v w
  have e := h.lt
  have t : c < s.values.length := by unfold last at *; omega
  by_cases r : marked s u b y
  · have z := d.bounds l t (f.mpr r)
    have k₀ := h.base
    have q₀ := q.base
    have k₁ : M = L+1 := by omega
    unfold marked at r
    rw [k₁,levelAt,levelAt,if_pos r,if_pos r]
    exact skip_read (by omega) _ _
  have z : ht u (c+b) = ht s c :=
    (d.rise _ l t).resolve_right (fun p₀ =>
      r (f.mp (show ht s c < ht u (c+b) by omega)))
  have k₁ := q.base.symm.trans (z.trans h.base)
  unfold marked at r
  rw [k₁,levelAt,levelAt,if_neg r,if_neg r]

theorem heat_edge (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : c < y) (w : y ≤ last s) (r : j ≤ N) (v₀ : y = last s → j < N)
    (g : h.ctx.InCone y) (i : ℕ) :
    localRef (a+b) (par (expand u N) (levelAt s u b H y i) (q.atCol j (y+b))) =
      localRef a (par (expand s N) i (h.atCol j y)) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := d.end_eq e
  have z : y+b ≤ last u := by omega
  rw [h.reference_row r v w v₀ g,q.reference_row r (Nat.add_lt_add_right v b) z
    (fun r => v₀ (by omega)) ((d.membership h q l (w.trans_lt e)).mpr g),
    d.source h q l (w.trans_lt e) g]
  exact d.relocate h.hit q.hit l j _ (l.trans v.le) (w.trans_lt e)

#print axioms heat_edge
end Paired

end Seed

end OneY.WeakTR
