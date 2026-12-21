import OneYTruth.WeakTR.HotShape

/-! The children of an unraised 3 in this interval. A possible child is the single adjacent 4. No cut can leave work between two such 3s. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

structure BaseCap (s : ZeroY.Expr) (a x : ℕ) : Prop where
  zero : ht s a = 0
  head : top s a = 1
  chip : Chip s x 1 2 a a

theorem BaseCap.lt (d : BaseCap s a x) : a < x :=
  (show anc s 0 a x from .direct d.chip.bottom).lt

theorem BaseCap.hit (d : BaseCap s a x) (l : x = last s) : Hit s 1 0 a := by
  subst x
  exact low_leaf d.chip (.inr ⟨rfl,rfl⟩) d.zero d.head

theorem BaseCap.keep (d : BaseCap s a x) (q : Fixes s u n) (l : x < n) :
    BaseCap u a x := ⟨(q.height (d.lt.trans l)).symm.trans d.zero,
  (q.topValue (d.lt.trans l)).symm.trans d.head,d.chip.keep q l⟩

theorem Cap.base (d : Cap s x a) (l : ht s x = 1) : BaseCap s a x := by
  obtain ⟨head,p,g,e⟩ := d
  have q : ht s x = ht s a+1 := g.ht
  have z : ht s a = 0 := by omega
  have eq := e.resolve_right (fun r => (by omega : ¬ 0 < ht s a) r.1)
  subst p
  rw [z] at g
  exact ⟨z,head,g⟩

theorem Shape.base (d : Shape s) (l : x < s.values.length) (v : ht s x = 1)
    (q : top s x = 2) : ∃ a, BaseCap s a x := by
  rcases d.tip x l with g|⟨a,t⟩
  · omega
  exact ⟨a,t.base v⟩

structure Ground (s : ZeroY.Expr) : Prop extends Shape s where
  flat : ∀ a x, x < s.values.length → BaseCap s a x →
    ∀ y, a < y → y < x → BaseCap s a y
  child : ∀ a x, BaseCap s a x →
    ∀ y, y < s.values.length → anc s 0 x y → y = x+1

theorem Ground.prefix (d : Ground s) (u₀ : Fixes s u n) (v : u.values.length ≤ n)
    (p : n ≤ s.values.length) : Ground u := by
  have r : Fixes u s n := ⟨fun _ g => (u₀.1 _ g).symm,fun _ g => (u₀.2 _ g).symm⟩
  refine ⟨d.toShape.prefix u₀ v p,?_,?_⟩
  · intro a x l h y i j
    exact (d.flat a x (l.trans_le (v.trans p)) (h.keep r (l.trans_le v)) y i j).keep
      u₀ (j.trans (l.trans_le v))
  intro a x h y l w
  exact d.child _ _ (h.keep r (w.lt.trans (l.trans_le v))) _ (l.trans_le (v.trans p))
    ((keep_anc u₀ (l.trans_le v)).mpr w)

theorem ground_initial : Ground theta := by
  have q (a x) (h : BaseCap theta a x) (l : x < theta.values.length) : x = 1 ∧ a = 0 := by
    have v : ∀ i : Fin 12, ht theta i.val = 1 → top theta i.val = 2 → i.val = 1 := by
      decide +kernel
    have w : x = 1 := v ⟨x,l⟩ h.chip.ht h.chip.top
    have := h.lt
    omega
  refine ⟨initial_shape,?_,?_⟩
  · intro a x l h y i j
    have := q a x h l
    omega
  intro a x h y l w
  obtain ⟨rfl,rfl⟩ := q _ _ h (w.lt.trans l)
  have e := w.lt
  by_contra j
  have t : anc theta 0 1 3 := by
    rcases eq_or_lt_of_le (by omega : 3 ≤ y) with rfl|u
    · exact w
    exact between w (by decide) u
  exact no_through (show par theta 0 3 = some 0 from rfl) (by decide) t

#print axioms ground_initial

end Seed

end OneY.WeakTR
