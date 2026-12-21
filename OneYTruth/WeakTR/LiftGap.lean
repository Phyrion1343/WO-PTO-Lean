import OneYTruth.WeakTR.LiftBase

/-! The inserted level is rooted outside the paired suffix. No internal full ancestor of a marked column can occur at that level. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

structure Paired (s u : ZeroY.Expr) (a b H : ℕ) : Prop extends Aligned s u a b H where
  positive : 0 < H
  hidden : ∀ x, a ≤ x → x < s.values.length → marked s u b x →
    ExternalBelow u (a+b) (H+1) (x+b)

theorem Hot.paired (d : Hot s c H p) (N : ℕ) :
    Paired (expand s N) (expand s (N+1)) c (last s-c) H := by
  refine ⟨d.align_tail N,d.pos,?_⟩
  intro y l v g i z r k
  obtain ⟨j,x,t,w,u,rfl⟩ := d.cover_offset l v
  have q := (d.mask w u t).mp g
  rw [← d.farther w] at k
  have a₀ := (d.origin_mask w u (Nat.succ_le_succ t)).mp q
  have h := d.lt
  have z₀ : z ≤ c := by
    rcases (Nat.le_of_lt_succ r).eq_or_lt with eq|e
    · subst i
      exact (k.unique a₀).le
    exact ((k.earlier a₀ e).lt (e.trans_eq a₀.1.symm)).le
  omega

namespace Paired
variable (d : Paired s u a b H)
include d

theorem inverse_height (l : a ≤ x) (r : a ≤ y) (v : y < s.values.length)
    (g : full u (x+b) (y+b)) (w : marked s u b y) : H < ht u (x+b) := by
  have t := d.hidden y r v w
  exact le_of_not_gt (fun e => (Nat.add_le_add_right l b).not_gt
    (t _ _ e ⟨rfl,.inr g⟩))

theorem cone_iff (l : a ≤ x) (v : y < s.values.length) :
    full u (x+b) (y+b) ↔ full s x y := by
  refine ⟨?_,d.full_push l v⟩
  intro g
  have t := g.lt
  have w : x < s.values.length := by omega
  have r : a ≤ y := by omega
  have z := d.height l w
  by_cases k : marked s u b y
  · have b₀ := d.inverse_height l r v g k
    have j : levelAt s u b H y H ≤ ht u (x+b) := by
      unfold levelAt skipRow
      split_ifs <;> omega
    have p := d.pull l v H (down g j)
    have u₀ := (d.uniform _ _ l v p).mpr k
    have e : levelAt s u b H y (ht s x) = ht u (x+b) := by
      unfold marked at k u₀
      rw [z,levelAt,levelAt,if_pos k,if_pos u₀]
    exact d.pull l v _ (by rw [e];exact g)
  refine d.pull l v _ (down g ?_)
  unfold marked at k
  rw [levelAt,if_neg k]
  rcases d.rise x l w with e|e <;> omega

#print axioms Hot.paired
#print axioms cone_iff
end Paired

end Seed

end OneY.WeakTR
