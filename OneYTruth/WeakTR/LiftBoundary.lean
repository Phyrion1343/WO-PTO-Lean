import OneYTruth.WeakTR.LiftRead

/-! A raised boundary is read as the terminal in the preceding block. Its reference rows line up after the skipped position. -/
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
theorem boundary (h : Hot s c L p) (j : ℕ) :
    h.atCol (j+1) c = h.atCol j (last s) := by
  have t := h.lt
  rw [h.shift _ le_rfl,h.shift _ t.le,Nat.succ_mul]
  omega

theorem hot_parent (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N) (i : ℕ) :
    localRef (a+b) (par (expand u N) (levelAt s u b H y i) (q.atCol j (y+b))) =
      localRef a (par (expand s N) i (h.atCol j y)) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := d.end_eq e
  have z : y+b < last u := by omega
  by_cases m : y = c
  · subst y
    cases j with
    | zero =>
      have f : q.atCol 0 (c+b) = c+b := q.root_zero
      have g : h.atCol 0 c = c := h.root_zero
      have k₀ : par u (levelAt s u b H c i) (c+b) =
          par (expand u N) (levelAt s u b H c i) (c+b) :=
        ((frozen _ _).rows _).2 _ z
      rw [f,g,← k₀,← show par s i c = par (expand s N) i c from ((frozen _ _).rows i).2 _ w]
      exact d.parent _ v (w.trans e) i
    | succ j =>
      have g : h.ctx.InCone (last s) := h.inside h.leaf
      have z₀ : levelAt s u b H c i = levelAt s u b H (last s) i := by
        have m₀ := d.region h l e g
        unfold marked at m₀
        simp only [levelAt,m₀]
      rw [boundary h,boundary q,t,z₀]
      exact d.heat_edge h q l h.lt le_rfl (Nat.le_of_succ_le r) (fun _ => r) g i
  by_cases g : h.ctx.InCone y
  · exact d.heat_edge h q l ((h.cone_iff.mp g).resolve_left m).lt w.le r
      (fun f => (w.ne f).elim) g i
  rw [h.side_row r w g,q.side_row r z (mt (d.membership h q l (w.trans e)).mp g)]
  exact d.relocate h.hit q.hit l j _ v (w.trans e)

#print axioms hot_parent
end Paired

end Seed

end OneY.WeakTR
