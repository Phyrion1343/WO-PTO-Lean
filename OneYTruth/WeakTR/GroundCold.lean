import OneYTruth.WeakTR.GroundHeat

/-! The ground heads of a bottom copy separate the original block from every later copy. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Ground.cold_root (d : Ground s) (h : Hit s 0 0 a) (l : b ≤ N)
    (v : x < last s) (t : BaseCap s a x) :
    Safe (expand s N) (column h b a) (column h b x) := by
  let L := last s-a
  have e := t.lt
  have w := cut_left h
  have r (z) (p : a ≤ z) : column h b z = z+b*L := Cold.move h p
  have m : column h b (last s) = last s + b*L := r _ w.le
  constructor
  · intro y i j
    rw [r _ le_rfl] at i
    rw [r _ e.le] at j
    have p : a < y-b*L := by omega
    have u : y-b*L < x := by omega
    have g := (d.flat _ _ (by have := lt_last v; omega) t _ p u).cold h l (u.trans v)
    rwa [r _ p.le,Nat.sub_add_cancel (show b*L ≤ y by omega)] at g
  intro y g u
  have q := u.lt
  have f : y < column h b (last s) := by
    by_contra! i
    have z : b < N := by
      rcases l.eq_or_lt with rfl|j
      · have a₀ : y < last s+b*L := (h.width b) ▸ g
        omega
      exact j
    have k : anc (expand s N) 0 (column h b x) (column h b (last s)) := by
      rcases i.eq_or_lt with rfl|p
      · exact u
      exact bottom_between u (Cold.mono h b v) p
    rw [← Cold.next] at k
    have ht₀ : ht (expand s N) (column h (b+1) a) = 0 :=
      (Cold.profile h (show b+1 ≤ N from z) w).1.trans t.zero
    exact (Nat.ne_of_gt (floor_le k).2) ht₀
  rw [m] at f
  rw [r _ e.le] at q
  have p : a < y-b*L := by omega
  have j : y-b*L < last s := by omega
  have eq : column h b (y-b*L) = y := by
    rw [r _ p.le,Nat.sub_add_cancel (show b*L ≤ y by omega)]
  rw [← eq] at u
  have g₀ := d.child _ _ t _ (j.trans (by have := lt_last v; omega))
    ((Cold.path h l (.inl j)).mp u)
  rw [r _ e.le]
  omega

theorem Ground.cold (d : Ground s) (h : Hit s 0 k c)
    (r : top s c = 1 ∨ k = 0) (N : ℕ) : Ground (expand s N) := by
  apply (d.toShape.cold h r N).make
  intro a x w g
  obtain ⟨b,y,l,v,rfl⟩ := old_column h w
  obtain ⟨j,t⟩ := Cold.profile h l v
  obtain ⟨z,f⟩ := d.toShape.base (by have := lt_last v; omega) (j.symm.trans g.ht)
    (t.symm.trans g.tip)
  rcases d.cold_before f v h r with e|⟨rfl,p⟩
  · have u : anc s k c (last s) := .direct h.1
    exact d.fixed_point (frozen s N) (down u (Nat.zero_le _))
      ((Cold.fixed h e).trans_lt e) g
  have eq := g.unique (f.cold h l v)
  subst a
  rcases p with rfl|⟨rfl,p⟩
  · exact d.cold_root h l v f
  exact d.cold_adjacent h l p f

#print axioms Ground.cold

end Seed

end OneY.WeakTR
