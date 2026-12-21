import OneYTruth.WeakTR.LiftBoundary

/-! Markers agree on all new edges at the floor, including the case where an unmarked cone rises through that height. -/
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

theorem hot_mark_edge (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N)
    (z : a ≤ x) (t : par (expand s N) H (h.atCol j y) = some x) :
    marked (expand s N) (expand u N) b x ↔ marked s u b y := by
  have e : last s < s.values.length := by unfold last at *;omega
  have reg (i : ℕ) (g : (par s i y).map (h.atCol j) = some x)
      (u₀ : i = H ∨ L ≤ i ∧ h.ctx.InCone y) :
      marked (expand s N) (expand u N) b x ↔ marked s u b y := by
    obtain ⟨b₀,f,rfl⟩ := Option.map_eq_some_iff.mp g
    have a₀ := (col_bound h.hit l j b₀).mp z
    have r₀ : anc s i b₀ y := .direct f
    rw [d.hot_mark h q l a₀ (r₀.lt.trans w) r]
    rcases u₀ with rfl|⟨u₁,u₂⟩
    · exact d.uniform _ _ a₀ (w.trans e) r₀
    exact (d.region h l (r₀.lt.trans (w.trans e)) ((h.same_cone r₀ u₁).mpr u₂)).symm.trans
      (d.region h l (w.trans e) u₂)
  by_cases m : y = c
  · subst y
    cases j with
    | zero =>
      apply reg H _ (.inl rfl)
      rw [show h.atCol 0 = id from funext (cut h.hit).parentCopy_zero,Option.map_id]
      rw [show h.atCol 0 c = c from h.root_zero] at t
      exact (((frozen _ _).rows H).2 _ w).trans t
    | succ j =>
      have p₀ := (floor_le (show anc (expand s N) H x (h.root (j+1)) from .direct t)).2
      rw [h.root_height r] at p₀
      obtain rfl := Option.some.inj (t.symm.trans ((h.seam r).inner _ d.positive p₀))
      exact d.hot_mark h q l l w (Nat.le_of_succ_le r)
  by_cases g : h.ctx.InCone y
  · have a₀ := ((h.cone_iff.mp g).resolve_left m).lt
    rw [h.reference_row r a₀ w.le (fun z₀ => (w.ne z₀).elim) g] at t
    apply reg _ t
    rcases lt_or_ge H L with t₀|t₀
    · exact .inl (if_pos t₀)
    exact .inr ⟨by rw [sourceRow,if_neg t₀.not_gt];exact le_max_left _ _,g⟩
  rw [h.side_row r w g] at t
  exact reg _ t (.inl rfl)

#print axioms hot_mark_edge
end Paired

end Seed

end OneY.WeakTR
