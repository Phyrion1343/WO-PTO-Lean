import OneYTruth.WeakTR.CapList

/-! Exposure never increases at a copied sender. At a hot seam the only possible surviving first chip is the previous terminal's own parent. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ} {h : Hit s K k c} (roll : Roll h N)
include roll

theorem Roll.exposed (v : x < (expand s N).values.length) (g : y < last s)
    (u : a ≤ y) (l : b ≤ N)
    (t : Exposed (expand s N) (column h b a) (column h b y) x) :
    ∃ z, z < last s ∧ Exposed s a y z ∧ column h b z = x := by
  have m : StrictMono (column h b) := fun _ _ k => RootIndexed.parentCopy_strict_mono _ _ k
  by_cases r : c ≤ a
  · obtain ⟨z,f,d,rfl,_⟩ := roll.front r (u.trans_lt g) v t.1
    refine ⟨z,f,⟨d,?_⟩,rfl⟩
    exact t.2.imp m.lt_iff_lt.mp (roll.back _ _ _ (r.trans d.1.spine.lt.le) g.le
      (by rw [h.width];exact column_lt h l g))
  have r' := lt_of_not_ge r
  rw [show column h b a = a from (cut h).parentCopy_good _ r'] at t
  obtain ⟨w,d⟩ := roll.fixed_front r' v t.1
  refine ⟨x,w.trans roll.paid.lt,?_,(cut h).parentCopy_good _ w⟩
  by_cases b₀ : c ≤ y
  · have cy : c ≤ column h b y := by
      unfold column
      rw [(cut h).parentCopy_bad _ b₀]
      omega
    exact d.beyond r' (w.trans roll.paid.lt) roll.paid roll.head (frozen s N) cy t b₀ g
  rw [show column h b y = y from (cut h).parentCopy_good _ (lt_of_not_ge b₀)] at t
  exact ⟨d,t.2.imp_right ((keep_anc (frozen s N) g).mpr)⟩

theorem Roll.across (v : x < (expand s N).values.length)
    (d : Cap s (last s) c) (len : y < (expand s N).values.length) (z : column h b (last s) ≤ y)
    (t : Exposed (expand s N) (column h b c) y x) :
    ∃ j, j < last s ∧ Front s c j ∧ par s 0 (last s) = some j ∧
      x = column h b j := by
  obtain ⟨j,w,f,rfl,_⟩ := roll.front le_rfl roll.paid.lt v t.1
  have m : StrictMono (column h b) := fun _ _ k => RootIndexed.parentCopy_strict_mono _ _ k
  have u := m w
  have k := t.2.resolve_left ((u.trans_le z).not_gt)
  have p : anc (expand s N) 0 (column h b j) (column h b (last s)) := by
    rcases z.eq_or_lt with rfl|z
    · exact k
    exact between k u z
  have q := roll.back _ _ _ f.1.spine.lt.le le_rfl (by have := k.lt;omega) p
  exact ⟨j,w,f,(f.1.companion d q).2,rfl⟩

#print axioms Roll.exposed
#print axioms Roll.across

end Seed

end OneY.WeakTR
