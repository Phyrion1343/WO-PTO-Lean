import OneYTruth.WeakTR.SuffixFlat

/-! Uniform extraction stability, without assuming that the first parent of the terminal lies inside the suffix. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.hot_of_pos (d : Cap s (last s) c) (z : 0 < ht s c) :
    ∃ p, Hot s c (ht s c) p := by
  obtain ⟨head,p,h,_⟩ := d
  exact ⟨p,z,rfl,head,h⟩

theorem SameTail.extracted (p₀ : SameTail s u a b) (d : Ground s) (f : Ground u)
    (h : Hit s 1 0 c) (q : Hit u 1 0 (c+b)) (l : a ≤ c) (N : ℕ) :
    SameTail (expand s N) (expand u N) a b := by
  have t := d.toShape.lift h
  have g := f.toShape.lift q
  have e := p₀.height l (t.spine.lt.trans_le (Nat.sub_le _ _))
  rcases Nat.eq_zero_or_pos (ht s c) with z|z
  · exact p₀.flat h q l d f (t.anchor z) (g.anchor (e.trans z)) N
  obtain ⟨p,w⟩ := t.hot_of_pos z
  obtain ⟨k,r⟩ := g.hot_of_pos (z.trans_eq e.symm)
  rw [e] at r
  exact p₀.raised w r l N

def Inside (s : ZeroY.Expr) (a : ℕ) :=
  (∃ k c, a ≤ c ∧ Hit s 0 k c) ∨ (∃ c, a ≤ c ∧ Hit s 1 0 c)

theorem SameTail.next (p₀ : SameTail s u a b) (d : Ground s) (f : Ground u)
    (g : Inside s a) (N : ℕ) :
    SameTail (expand s N) (expand u N) a b := by
  rcases g with ⟨k,c,l,h⟩|⟨c,l,h⟩
  · exact p₀.ordinary h (p₀.cold f.toShape h d.toShape l) l N
  exact p₀.extracted d f h (p₀.heat f.toShape d.toShape h l) l N

#print axioms SameTail.next

end Seed

end OneY.WeakTR
