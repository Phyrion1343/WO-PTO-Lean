import OneYTruth.WeakTR.CapStock

/-! Full classification of inherited upper leaves under a nonzero-row payment, in either direction. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Shape.prior_cap (d : Shape s) (l : x < last s) (z : top s x = 2) :
    ∃ a, Cap s x a := by
  rcases d.tip x (by have := lt_last l; omega) with t|t
  · omega
  exact t

theorem Shape.cold_cap (d : Shape s) (h : Hit s 0 k c) (r : 0 < k)
    (l : b ≤ N) (v : x < last s) (a' : Cap (expand s N) (column h b x) y) :
    ∃ a, Cap s x a ∧ y = column h b a ∧ (c ≤ a ∨ x < c) := by
  obtain ⟨a,t⟩ := d.prior_cap v ((Cold.profile h l v).2.symm.trans a'.profile.2.1)
  exact ⟨a,t,a'.owner (t.cold h (d.regular h) l v),t.cold_cut h d v r⟩

theorem Shape.hot_cap (d : Shape s) (h : Hot s c H p)
    (l : b ≤ N) (v : x < last s) (a' : Cap (expand s N) (h.atCol b x) y) :
    ∃ a, Cap s x a ∧ y = h.atCol b a ∧ (c ≤ a ∨ x < c) := by
  obtain ⟨a,t⟩ := d.prior_cap v ((h.tip l v).symm.trans a'.profile.2.1)
  exact ⟨a,t,a'.owner (t.hot h l v),t.hot_cut h.hit d v⟩

theorem Shape.low_cap (d : Ground s) (h : Hit s 1 0 c) (g : BaseCap s c (last s))
    (l : b ≤ N) (v : x < last s) (a' : Cap (expand s N) (column h b x) y) :
    ∃ a, Cap s x a ∧ y = column h b a ∧ (c ≤ a ∨ x < c) := by
  obtain ⟨a,t⟩ := d.toShape.prior_cap v ((column_rows h l v 0 0
    (fun _ => le_rfl)).1.symm.trans a'.profile.2.1)
  rcases t.hot_cut h d.toShape v with i|j
  · have e : c < x := i.trans_lt t.spine.lt
    have u := d.flat c (last s) (by have := lt_last v; omega) g x e v
    have eq := t.owner (show Cap s x c from
      ⟨g.head,c,by rw [g.zero]; exact u.chip,.inl rfl⟩)
    subst a
    obtain ⟨eq,b'⟩ := Low.head h g l
    have cap : Cap (expand s N) (column h b x) (column h b c) :=
      ⟨b',_,by rw [eq]; exact Low.child h g u v l,.inl rfl⟩
    exact ⟨c,t,a'.owner cap,.inl le_rfl⟩
  have f := t.spine.lt.trans j
  rw [show column h b x = x from (cut h).parentCopy_good b j] at a'
  have p : Cap (expand s N) x a := by
    have z := frozen s N
    obtain ⟨q,p,k,w⟩ := t
    refine ⟨(z.topValue (f.trans g.lt)).symm.trans q,p,?_,?_⟩
    · rw [← show ht s a = ht (expand s N) a from z.height (f.trans g.lt)]
      exact k.keep z v
    rcases w with rfl|⟨m,n⟩
    · exact .inl rfl
    rw [← show ht s a = ht (expand s N) a from z.height (f.trans g.lt)]
    exact .inr ⟨m,n.keep z ((show anc s 0 p x from .direct k.bottom).lt.trans v)⟩
  exact ⟨a,t,(a'.owner p).trans ((cut h).parentCopy_good b f).symm,.inr j⟩

#print axioms Shape.low_cap
#print axioms Shape.hot_cap

end Seed

end OneY.WeakTR
