import OneYTruth.WeakTR.ChipSplit

/-! A first chip of a frozen owner can never become newly exposed to a copied positive sender. The proof uses only bottom ancestry and the fact that the cut is an ordinary point. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Front.before (q : Front s a x) (l : a < c) (v : x < last s)
    (h : anc s 0 c (last s)) (t : top s c = 1) : x < c :=
  (q.1.complete v h t).resolve_left l.not_ge

theorem Front.behind (q : Front s a x) (l : a < c) (v : x < last s)
    (h : anc s 0 c (last s)) (t : top s c = 1)
    (f : Fixes s u (last s)) (p : c ≤ y) (w : Exposed u a y x) : Exposed s a c x := by
  have m := q.before l v h t
  have b := w.2.resolve_left (by omega)
  rcases p.eq_or_lt with rfl|p
  · exact ⟨q,.inr ((keep_anc f h.lt).mpr b)⟩
  exact ⟨q,.inr ((keep_anc f h.lt).mpr (between b m p))⟩

theorem Front.beyond (q : Front s a x) (l : a < c) (v : x < last s)
    (h : anc s 0 c (last s)) (t : top s c = 1)
    (f : Fixes s u (last s)) (p : c ≤ y) (w : Exposed u a y x)
    (g : c ≤ z) (e : z < last s) : Exposed s a z x := by
  have m := q.before l v h t
  have b := (q.behind l v h t f p w).2.resolve_left m.not_gt
  exact ⟨q,.inr (between (b.trans h) (m.trans_le g) e)⟩

theorem Front.kept (q : Front s a x) (v : x < n) (l : Fixes s u n) :
    Front u a x := by
  have m := q.1.spine.lt.trans v
  have g : ht u a = ht s a := (l.height m).symm
  have p := q.1
  obtain ⟨e,z,b,t⟩ := p
  have h : z = a := Option.some.inj (b.bottom.symm.trans q.2)
  subst z
  exact ⟨⟨(l.topValue m).symm.trans e,a,by rw [g];exact b.keep l v,.inl rfl⟩,
    ((l.rows 0).2 _ v).symm.trans q.2⟩

#print axioms Front.beyond
#print axioms Front.kept

end Seed

end OneY.WeakTR
