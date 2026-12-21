import OneYTruth.WeakTR.SuffixRow

/-! Internal contour moves on corresponding suffixes have the same parent signatures, including the terminal at the preceding boundary. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Hot.seam_row (h : Hot s c H p) (l : j+1 ≤ N) (i : ℕ) :
    par (expand s N) i (h.atCol (j+1) c) =
      (par s (sourceRow H j i) (last s)).map (h.atCol j) := by
  have e : h.atCol (j+1) c = h.atCol j (last s) := by
    have := h.lt
    rw [h.shift _ le_rfl,h.shift _ this.le,Nat.succ_mul]
    omega
  rw [e]
  exact h.reference_row (Nat.le_of_succ_le l) h.lt le_rfl (fun _ => l) (h.inside h.leaf) i

theorem Hot.side_row (h : Hot s c H p) (l : j ≤ N) (w : y < last s)
    (g : ¬h.ctx.InCone y) (i : ℕ) :
    par (expand s N) i (h.atCol j y) = (par s i y).map (h.atCol j) := by
  rw [h.raw _ w l]
  exact h.ctx.parent_outside_all (r:=i) w.le g j

theorem SameTail.hot_parent (p₀ : SameTail s u a b) (h : Hot s c H p)
    (q : Hot u (c+b) H k) (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) (i : ℕ) :
    localRef (a+b) (par (expand u N) i (q.atCol j (y+b))) =
      localRef a (par (expand s N) i (h.atCol j y)) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := p₀.end_eq (v.trans w.le) e
  have z : y+b < last u := by omega
  have u₀ := p₀.cone h q l (w.trans e)
  by_cases m : y = c
  · subst y
    cases j with
    | zero =>
      rw [h.shift _ le_rfl,q.shift _ le_rfl,Nat.zero_mul,Nat.zero_mul,
        Nat.add_zero,Nat.add_zero,
        ← show par s i c = par (expand s N) i c from ((frozen _ _).rows i).2 _ w,
        ← show par u i (c+b) = par (expand u N) i (c+b) from ((frozen _ _).rows i).2 _ z]
      exact congrArg (fun g => g.2.2 i) (p₀.sign c l (w.trans e))
    | succ j =>
      rw [h.seam_row r,q.seam_row r,t]
      exact p₀.relocate h.hit q.hit l j _ (v.trans w.le) e
  by_cases g : h.ctx.InCone y
  · have d := ((h.cone_iff.mp g).resolve_left m).lt
    rw [h.reference_row r d w.le (fun f => (w.ne f).elim) g,
      q.reference_row r (Nat.add_lt_add_right d b) z.le (fun f => (z.ne f).elim) (u₀.mpr g)]
    exact p₀.relocate h.hit q.hit l j _ v (w.trans e)
  rw [h.side_row r w g,q.side_row r z (mt u₀.mp g)]
  exact p₀.relocate h.hit q.hit l j i v (w.trans e)

#print axioms SameTail.hot_parent

end Seed

end OneY.WeakTR
