import OneYTruth.WeakTR.Duo

/-! A dormant triple keeps its bottom parent and first-row address. Its carrier heights follow the current owner. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

structure Resting (s : ZeroY.Expr) (a x y z : ℕ) : Prop extends Duo s a x y where
  tall : 2 ≤ ht s a
  exit : Chip s z 2 1 y a

theorem Resting.lt (d : Resting s a x y z) : y < z :=
  (band s 0 0).forest.parent_left d.exit.bottom

theorem resting (v : b ≤ m) : Resting (F m) 7 (Seed.f b) (Seed.g b) (Seed.t b) := by
  obtain ⟨p,q,r,l⟩ := packets v
  have h : ht (F m) 7 = 2 := p.ht
  exact ⟨⟨by rw [h]; decide,p.top,by rw [h]; exact q,by rw [h]; exact r⟩,h.ge,l⟩

theorem Resting.keep (d : Resting s a x y z) (k : Fixes s u n) (l : z < n) :
    Resting u a x y z := by
  have r := d.lt.trans l
  have p := (carry_fixed k).pair d.toDuo r
  exact ⟨p,d.tall.trans ((carry_fixed k).taller (d.start.trans (d.order.trans r))),
    d.exit.keep k l⟩

theorem Resting.cold (d : Resting s a x y z) (h : Hit s 0 k c)
    (q : top s c = 1 ∨ k = 0) (l : b ≤ N) (v : z < last s) (e : z ≠ c) :
    Resting (expand s N) (column h b a) (column h b x) (column h b y) (column h b z) := by
  have u := Cold.whole h q l
  have j := Cold.profile h l v
  refine ⟨u.pair d.toDuo (d.lt.trans v),
    d.tall.trans (u.taller (d.start.trans (d.order.trans (d.lt.trans v)))),
    Chip.of_top (j.1.trans d.exit.ht) (j.2.trans d.exit.top) ?_ ?_⟩
  · rw [Cold.leg h l v (.inl e),show par s 0 z = some y from d.exit.bottom]; rfl
  intro i a₀ t
  rw [Cold.leg h l v (.inl e),show par s i z = some a from d.exit.inner i a₀ t]; rfl

#print axioms Resting.cold

end Seed

end OneY.WeakTR
