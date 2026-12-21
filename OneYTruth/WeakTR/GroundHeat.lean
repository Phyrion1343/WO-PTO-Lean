import OneYTruth.WeakTR.GroundFence

/-! Every old ground cap lies strictly left of a positive lift. The new heads cannot contribute one. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def Safe (s : ZeroY.Expr) (a x : ℕ) :=
    (∀ y, a < y → y < x → BaseCap s a y) ∧
    ∀ y, y < s.values.length → anc s 0 x y → y = x+1

theorem Shape.make (d : Shape s)
    (z : ∀ a x, x < s.values.length → BaseCap s a x → Safe s a x) : Ground s :=
  ⟨d,fun _ _ t h => (z _ _ t h).1,fun _ _ q _ l h => (z _ _ (h.lt.trans l) q).2 _ l h⟩

theorem Ground.hot (d : Ground s) (h : Hot s c H p) (N : ℕ) :
    Ground (expand s N) := by
  apply (d.toShape.hot h N).make
  intro a x l t
  obtain ⟨b,y,k,v,rfl⟩ := old_column h.hit l
  have w : top s y = 2 := (h.tip k v).symm.trans t.tip
  have r : ht s y = 1 := by
    have j := t.ht
    change ht (expand s N) (h.atCol b y) = 1 at j
    rw [h.height k v] at j
    split at j
    next g =>
      have q := h.floor.symm.trans_le g.1
      change H ≤ ht s y at q
      have := h.pos
      omega
    exact j
  obtain ⟨u,g⟩ := d.toShape.base (by have := lt_last v; omega) r w
  have e := d.hot_before g v h
  apply d.fixed_point (frozen s N) (down (h.leaf.above h.base h.pos) (Nat.zero_le _)) _ t
  rw [show column h.hit b y = y from (OneY.WeakTR.cut h.hit).parentCopy_good b e]
  exact e

theorem BaseCap.cold (d : BaseCap s a x) (h : Hit s 0 0 c) (l : b ≤ N)
    (v : x < last s) : BaseCap (expand s N) (column h b a) (column h b x) := by
  obtain ⟨j,t⟩ := Cold.profile h l (d.lt.trans v)
  refine ⟨j.trans d.zero,t.trans d.head,
    Chip.of_top ((Cold.profile h l v).1.trans d.ht) ((Cold.profile h l v).2.trans d.tip)
      ?_ (by intros; omega)⟩
  rw [Cold.leg h l v (.inr rfl),show par s 0 x = some a from d.chip.bottom]
  rfl

theorem Ground.cold_adjacent (d : Ground s) (h : Hit s 0 0 x) (l : b ≤ N)
    (v : last s = x+1) (t : BaseCap s a x) :
    Safe (expand s N) (column h b a) (column h b x) := by
  have r : x < last s := by omega
  have w (j : ℕ) : column h j x = x+j := by
    rw [Cold.move h le_rfl,show last s-x = 1 by omega,Nat.mul_one]
  have p (j : ℕ) (k : j ≤ N) : BaseCap (expand s N) a (x+j) := by
    have e := t.cold h k r
    rwa [Cold.fixed h t.lt,w] at e
  rw [Safe,Cold.fixed h t.lt,w]
  constructor
  · intro y i j
    rcases lt_or_ge y x with u|u
    · exact (d.flat _ _ (by have := lt_last r; omega) t _ i u).keep (frozen s N) (u.trans r)
    simpa only [Nat.add_sub_of_le u] using p (y-x) (by omega)
  intro y g u
  have q : y < last s + N*(last s-x) := (h.width N) ▸ g
  rw [show last s-x = 1 by omega,Nat.mul_one] at q
  have := u.lt
  have f : BaseCap (expand s N) a y := by
    simpa only [Nat.add_sub_of_le (show x ≤ y by omega)] using p (y-x) (by omega)
  exact (no_through f.chip.bottom (lt_of_lt_of_le t.lt (Nat.le_add_right x b)) u).elim

#print axioms Ground.hot
#print axioms Ground.cold_adjacent

end Seed

end OneY.WeakTR
