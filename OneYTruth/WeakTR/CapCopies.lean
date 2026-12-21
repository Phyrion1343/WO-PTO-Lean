import OneYTruth.WeakTR.InitialShape

/-! Translation of both kinds of sponsors. At ground level one must separately control the bottom edge. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.copy (d : Cap s x a) (t : Carry s u n f) (l : x < n)
    (base : ht s a = 0 → Chip s x 1 2 a a →
      ht u (f a) = 0 ∧ Chip u (f x) 1 2 (f a) (f a)) : Cap u (f x) (f a) := by
  have v : a < n := lt_trans (show a < x from
    ((layers (word s) 1).row.forest.parent_left d.fires.1)) l
  obtain ⟨q,p,c,e⟩ := d
  refine ⟨(t.tip v).trans q, f p,?_⟩
  rcases Nat.eq_zero_or_pos (ht s a) with h|h
  · have eq := e.resolve_right (fun r => (by omega : ¬ 0 < ht s a) r.1)
    subst p
    rw [h] at c
    obtain ⟨a₀,g⟩ := base h c
    rw [a₀]
    exact ⟨g,.inl rfl⟩
  refine ⟨t.leaf c h l,?_⟩
  rcases e with w|⟨_,k⟩
  · exact .inl (congrArg f w)
  have v' : anc s 0 p x := .direct c.bottom
  exact .inr ⟨h.trans_le (t.taller v),t.leaf k h (v'.lt.trans l)⟩

theorem Cap.cold (d : Cap s x a) (h : Hit s 0 k c) (r : top s c = 1 ∨ k = 0)
    (l : b ≤ N) (v : x < last s) :
    Cap (expand s N) (column h b x) (column h b a) := by
  apply d.copy (Cold.whole h r l) v
  intro j g
  have v' : anc s 0 a x := .direct g.bottom
  have e : x ≠ c ∨ k = 0 := r.imp_left fun z t => by
    subst c
    exact (by decide : (2:ℕ) ≠ 1) (g.top.symm.trans z)
  refine ⟨(Cold.profile h l (v'.lt.trans v)).1.trans j,
    Chip.of_top ((Cold.profile h l v).1.trans g.ht)
      ((Cold.profile h l v).2.trans g.top) ?_ (by intros; omega)⟩
  rw [Cold.leg h l v e,show par s 0 x = some a from g.bottom]; rfl

theorem Cap.hot (d : Cap s x a) (h : Hot s c H p)
    (l : b ≤ N) (v : x < last s) :
    Cap (expand s N) (h.atCol b x) (h.atCol b a) := by
  apply d.copy (h.whole l) v
  intro j g
  have v' : anc s 0 a x := .direct g.bottom
  have i := h.pos
  have r := h.base
  have e : x ≠ c := fun t => by
    subst c
    exact (by decide : (2:ℕ) ≠ 1) (g.top.symm.trans h.head)
  have off (y) (u : ht s y ≤ 1) (z : y ≠ c) : ¬ h.ctx.InCone y := by
    intro k
    have w := full_lt ((h.cone_iff.mp k).resolve_left z)
    omega
  have q : ht s x = 1 := g.ht
  refine ⟨?_,Chip.of_top ?_ ((h.tip l v).trans g.top) ?_ (by intros; omega)⟩
  · rw [h.height l (v'.lt.trans v),if_neg (off a (by omega) (by rintro rfl; omega)),j]
  · rw [h.height l v,if_neg (off x q.le e),q]
  rw [h.bottom e v l,show par s 0 x = some a from g.bottom]; rfl

#print axioms Cap.hot
#print axioms Cap.cold

end Seed

end OneY.WeakTR
