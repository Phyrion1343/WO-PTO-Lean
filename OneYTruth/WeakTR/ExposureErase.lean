import OneYTruth.WeakTR.ExposureLift

/-! Erasing a tail cannot increase the visible inventory. No hypothesis on the terminal payment is needed. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.before (f : Fixes s u n) (v : x < n) (d : Cap u x a) :
    Cap s x a := by
  have m := d.spine.lt.trans v
  have k : Fixes u s n := ⟨fun _ j => (f.1 _ j).symm,fun _ j => (f.2 _ j).symm⟩
  have eq : ht s a = ht u a := f.height m
  obtain ⟨t,p,b,h⟩ := d
  refine ⟨(f.topValue m).trans t,p,?_,?_⟩
  · rw [eq]; exact b.keep k v
  rcases h with rfl|⟨r,q⟩
  · exact .inl rfl
  rw [eq]
  exact .inr ⟨r,q.keep k ((show anc u 0 p x from .direct b.bottom).lt.trans v)⟩

theorem exposure_erase (f : Fixes s u n) (l : u.values.length ≤ n)
    (r : n ≤ s.values.length) (v : y < n) :
    priceIndex u a y ≤ priceIndex s a y := by
  have sub (x) : children u a x ⊆ children s a x := by
    intro z p
    obtain ⟨j,t,e⟩ := child_iff.mp p
    exact child_iff.mpr ⟨j.trans_le (l.trans r), t.before f (j.trans_le l),
      (((f.rows 0).2 z (j.trans_le l))).trans e⟩
  apply Finset.sup_le
  intro x e
  obtain ⟨h,⟨t,b⟩,p⟩ := visible_iff.mp e
  have m := h.trans_le l
  have q : Exposed s a y x := ⟨⟨t.before f m,((f.rows 0).2 _ m).trans b⟩,
    p.imp_right (keep_anc f v).mpr⟩
  exact (Nat.succ_le_succ (Finset.card_le_card (sub x))).trans (visible_le (m.trans_le r) q)

#print axioms exposure_erase

end Seed

end OneY.WeakTR
