import OneYTruth.WeakTR.GroundShape

/-! A ground cap below the cut is protected by the discarded terminal. At or beyond it only a bottom-row payment is possible. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem BaseCap.tip (d : BaseCap s a x) : top s x = 2 := d.chip.top
theorem BaseCap.ht (d : BaseCap s a x) : Seed.ht s x = 1 := d.chip.ht

theorem BaseCap.unique (d : BaseCap s a x) (e : BaseCap s b x) : a = b :=
  Option.some.inj (d.chip.bottom.symm.trans e.chip.bottom)

theorem Ground.cut (d : Ground s) (q : BaseCap s a x) (t : x < last s)
    (h : anc s 0 c (last s)) (j : c ≤ x) :
    c = a ∨ c = x ∧ last s = x+1 := by
  have l := lt_last t
  rcases lt_trichotomy c a with u|u|u
  · have e := floor_le (between h u (q.lt.trans t))
    have := q.zero
    omega
  · exact .inl u
  have p : BaseCap s a c := by
    rcases j.eq_or_lt with rfl|e
    · exact q
    exact d.flat a x (by omega) q _ u e
  have k := d.child _ _ p _ (by omega) h
  exact .inr ⟨by omega,by omega⟩

theorem Ground.early (d : Ground s) (q : BaseCap s a x) (t : x < last s)
    (h : anc s 0 c (last s)) (j : x < c)
    (r : Fixes s u (last s)) (k : anc u 0 x y) : y = x+1 := by
  have l := lt_last t
  have g : ¬anc s 0 x c := fun w => by
    have := d.child _ _ q _ (by omega) (w.trans h)
    have := h.lt
    omega
  have lt : y < c := by
    by_contra! e
    apply g
    apply (keep_anc r h.lt).mpr
    rcases e.eq_or_lt with rfl|p
    · exact k
    exact between k j p
  exact d.child _ _ q y (by have := h.lt; omega)
    ((keep_anc r (lt.trans h.lt)).mpr k)

theorem Ground.hot_before (d : Ground s) (q : BaseCap s a x) (t : x < last s)
    (h : Hot s c H p) : x < c := by
  by_contra! e
  rcases d.cut q t (down (h.leaf.above h.base h.pos) (Nat.zero_le _)) e with rfl|⟨rfl,_⟩
  · have := q.zero; have := h.base; have := h.pos; omega
  have := q.tip; have := h.head; omega

theorem Ground.cold_before (d : Ground s) (q : BaseCap s a x) (t : x < last s)
    (h : Hit s 0 k c) (w : top s c = 1 ∨ k = 0) :
    x < c ∨ k = 0 ∧ (c = a ∨ c = x ∧ last s = x+1) := by
  rcases lt_or_ge x c with j|j
  · exact .inl j
  have e : anc s k c (last s) := .direct h.1
  have l := d.cut q t (down e (Nat.zero_le _)) j
  refine .inr ⟨?_,l⟩
  rcases l with rfl|⟨rfl,_⟩
  · have := q.zero; have := floor_le e; omega
  have := q.tip
  omega

theorem Ground.fixed_point (d : Ground s) (r : Fixes s u (last s))
    (h : anc s 0 c (last s)) (e : x < c) (q : BaseCap u a x) :
    (∀ y, a < y → y < x → BaseCap u a y) ∧
    ∀ y, y < u.values.length → anc u 0 x y → y = x+1 := by
  have g := e.trans h.lt
  have j := q.keep (s:=u) (u:=s) (n:=last s)
    ⟨fun _ l => (r.1 _ l).symm,fun _ l => (r.2 _ l).symm⟩ g
  exact ⟨fun _ i k => (d.flat _ _ (by have := lt_last g; omega) j _ i k).keep r (k.trans g),
    fun _ _ => d.early j g h e r⟩

#print axioms Ground.cold_before
#print axioms Ground.hot_before

end Seed

end OneY.WeakTR
