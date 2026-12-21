import OneYTruth.WeakTR.RaisedOrigin

/-! Agreement of all lower row roots in an ordinary payment. Their columns lie strictly before the cut and remain fixed across all copies. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Origin.early (o : Origin s i a (last s)) (h : Hit s 0 k c) (l : i < k) :
    a < c := by
  have w : anc s k c (last s) := .direct h.1
  exact (o.back w l.le).lt (l.trans_le (floor_le w).1)

theorem Origin.fixed (o : Origin s i a y) (v : y < last s)
    (w : anc s i y (last s)) (h : Hit s 0 k c) (l : i < k) (m : b ≤ N) :
    Origin (expand s N) i a (column h b y) := by
  have f := o.cold h m v
  rwa [Cold.fixed h ((o.edge w le_rfl).early h l)] at f

theorem Origin.shared (h : Hit s 0 k c) (l : i < k)
    (w : anc s i y (last s)) (m : b ≤ N) :
    ∃ a, a < c ∧ Origin s i a c ∧ Origin s i a y ∧
      Origin (expand s N) i a (column h b c) ∧ Origin (expand s N) i a (column h b y) := by
  have p : anc s k c (last s) := .direct h.1
  obtain ⟨a,d⟩ := Origin.exists_at (floor_le w).1
  have r := d.edge w le_rfl
  have z := r.back p l.le
  exact ⟨a,r.early h l,z,d,z.fixed p.lt (down p l.le) h l m,d.fixed w.lt w h l m⟩

theorem Origin.restricted (o : Origin s i a y) (d : Fixes s u n) (h : y < n) :
    Origin u i a y := by
  have t : a < n := o.2.elim (fun e => e.symm ▸ h) (fun e => e.lt.trans h)
  exact ⟨(d.height t).symm.trans o.1,o.2.imp_right (keep_full d h)⟩

theorem Origin.regress (h : Hit s 0 k c) (l : b ≤ N) (v : y < last s)
    (o : Origin (expand s N) i a (column h b y)) :
    ∃ x, Origin s i x y ∧ a = column h b x := by
  have t : i ≤ ht s y := by
    rw [← (Cold.profile h l v).1,← o.1]
    exact o.2.elim (fun e => e ▸ le_rfl) (fun e => (full_lt e).le)
  obtain ⟨x,r⟩ := Origin.exists_at t
  exact ⟨_,r,o.unique (r.cold h l v)⟩

#print axioms Origin.shared
#print axioms Origin.regress

end Seed

end OneY.WeakTR
