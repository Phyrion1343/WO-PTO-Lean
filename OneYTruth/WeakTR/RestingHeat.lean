import OneYTruth.WeakTR.Resting

/-! A sleeping exit remains at height two under heat. Its payment follows the translated owner even in a lifted copy. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Resting.pays (d : Resting s a x y z) : BadAt (word s) 0 1 z a :=
  chip_hit d.exit

theorem Resting.hot (d : Resting s a x y z) (h : Hot s c H p)
    (tall : 2 ≤ H) (l : b ≤ N) (v : z < last s) (e : z ≠ c) :
    Resting (expand s N) (h.atCol b a) (h.atCol b x) (h.atCol b y) (h.atCol b z) := by
  have u := h.whole l
  have outside : ¬ h.ctx.InCone z := by
    intro t
    have r := full_lt ((h.cone_iff.mp t).resolve_left e)
    rw [h.base,show ht s z = 2 from d.exit.ht] at r
    exact (Nat.not_lt_of_ge tall) r
  refine ⟨u.pair d.toDuo (d.lt.trans v),
    d.tall.trans (u.taller (d.start.trans (d.order.trans (d.lt.trans v)))),
    Chip.of_top ?_ ((h.tip l v).trans d.exit.top) ?_ ?_⟩
  · rw [h.height l v,if_neg outside]; exact d.exit.ht
  · rw [h.bottom e v l,show par s 0 z = some y from d.exit.bottom]; rfl
  intro i a₀ t
  rw [h.raw _ v l]
  exact (h.ctx.parent_outside_all (r:=i) v.le outside b).trans (by
    rw [show (h.ctx.mountain.row i).parent z = some a from d.exit.inner i a₀ t]
    rfl)

theorem Resting.owner (d : Resting s a x y z) (h : Hot s a H p)
    (l : b ≤ N) (v : z < last s) :
    Resting (expand s N) (h.atCol b a) (h.atCol b x) (h.atCol b y) (h.atCol b z) ∧
    ht (expand s N) (h.atCol b a) = H+b ∧
    Hit (crop (expand s N) (h.atCol b z)) 0 1 (h.atCol b a) := by
  have r := d.hot h (d.tall.trans_eq h.base) l v (d.start.trans (d.order.trans d.lt)).ne'
  refine ⟨r,?_,bad_crop (h.in_range l v) r.pays⟩
  rw [h.height l h.lt,if_pos (h.cone_iff.mpr (.inl rfl)),h.base]

#print axioms Resting.owner

end Seed

end OneY.WeakTR
