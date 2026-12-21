import OneYTruth.WeakTR.RowOrigin

/-! Every new row in a heated cone has its own earlier owner, and the old origin moves with the same copy. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Hot
variable (d : Hot s a H p)
include d

theorem extra_origin (l : b ≤ N) (v : y < last s) (q : d.ctx.InCone y) (r : j < b) :
    Origin (expand s N) (H+j) (d.root j) (d.atCol b y) := by
  have w := d.span r l
  refine ⟨d.root_height (r.le.trans l),.inr ?_⟩
  rcases d.cone_iff.mp q with rfl|h
  · exact w
  exact extend w (d.allRows h v l)

theorem lifted_origin (l : b ≤ N) (v : y < last s) (q : d.ctx.InCone y)
    (r : H ≤ i) (o : Origin s i x y) :
    Origin (expand s N) (i+b) (d.atCol b x) (d.atCol b y) := by
  have e : d.ctx.InCone x := by
    rcases o.2 with rfl|h
    · exact q
    exact (d.same_cone h (r.trans_eq o.1.symm)).mpr q
  have t : x < last s := o.2.elim (fun h => h.symm ▸ v) (fun h => h.lt.trans v)
  refine ⟨by rw [d.height l t,if_pos e,o.1],?_⟩
  exact o.2.imp (congrArg _) (fun h => d.allRows h v l)

theorem fixed_origin (l : b ≤ N) (v : y < last s) (q : i < H ∨ ¬ d.ctx.InCone y)
    (o : Origin s i x y) :
    Origin (expand s N) i (d.atCol b x) (d.atCol b y) := by
  have e : ¬ d.ctx.InCone x := by
    intro g
    rcases q with t|t
    · exact t.not_ge ((d.floor.symm.trans_le g.1).trans_eq o.1)
    exact t (o.2.elim (fun h => h ▸ g) (fun h => d.cone_down h g))
  have t : x < last s := o.2.elim (fun h => h.symm ▸ v) (fun h => h.lt.trans v)
  refine ⟨by rw [d.height l t,if_neg e,o.1],?_⟩
  exact o.2.imp (congrArg _) (fun h => d.allRows h v l)

/-- Total inverse description of all active roots, including the top of a column. -/
theorem read_origin (l : b ≤ N) (v : y < last s)
    (o : Origin (expand s N) i x (d.atCol b y)) :
    (∃ z, Origin s i z y ∧ (i < H ∨ ¬d.ctx.InCone y) ∧ x = d.atCol b z) ∨
    (d.ctx.InCone y ∧ ∃ j, j < b ∧ i = H+j ∧ x = d.root j) ∨
    (d.ctx.InCone y ∧ ∃ j z, H ≤ j ∧ Origin s j z y ∧ i = j+b ∧ x = d.atCol b z) := by
  have m : i ≤ ht (expand s N) (d.atCol b y) := by
    rw [← o.1]
    exact o.2.elim (fun e => e ▸ le_rfl) (fun t => (full_lt t).le)
  rw [d.height l v] at m
  by_cases h : i < H ∨ ¬d.ctx.InCone y
  · have a : i ≤ ht s y := by
      split at m
      next t => exact (h.resolve_right (not_not.mpr t)).le.trans (d.floor.symm.trans_le t.1)
      exact m
    obtain ⟨z,u⟩ := Origin.exists_at a
    exact .inl ⟨z,u,h,o.unique (d.fixed_origin l v h u)⟩
  push Not at h
  rw [if_pos h.2] at m
  by_cases u : i < H+b
  · have e : i = H+(i-H) := by omega
    have g := d.extra_origin l v h.2 (show i-H < b by omega)
    rw [← e] at g
    exact .inr (.inl ⟨h.2,i-H,by omega,e,o.unique g⟩)
  obtain ⟨z,k⟩ := Origin.exists_at (s:=s) (y:=y) (i:=i-b) (by omega)
  have w := d.lifted_origin l v h.2 (show H ≤ i-b by omega) k
  rw [Nat.sub_add_cancel (show b ≤ i by omega)] at w
  exact .inr (.inr ⟨h.2,i-b,z,by omega,k,by omega,o.unique w⟩)

#print axioms read_origin
end Hot

end Seed

end OneY.WeakTR
