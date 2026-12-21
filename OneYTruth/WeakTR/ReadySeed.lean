import OneYTruth.WeakTR.Twins

/-! The lowered last entry bypasses its equal left neighbour and exposes the sponsor. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s s' : ZeroY.Expr} {h x z p a n m b : ℕ}

theorem Chip.keep (u : Chip s x h z p a)
    (e : (word s).row.AgreesBelow (word s').row n) (v : x < n) : Chip s' x h z p a :=
  ⟨(e.height v).symm.trans u.ht,((e.rows h).1 _ v).symm.trans u.tip,
    (e.2 _ v).symm.trans u.bottom,fun r l j => ((e.rows r).2 _ v).symm.trans (u.inner r l j)⟩

structure Loaded (m : ℕ) (s : ZeroY.Expr) : Prop where
  last : s.values.length-1 = t m
  head : Chip s 7 2 1 3 3
  front : ∀ b, b ≤ m → Chip s (f b) 3 2 7 7
  back : ∀ b, b ≤ m → Chip s (g b) 3 2 (f b) 7
  intact : ∀ b, b < m → Chip s (t b) 2 1 (g b) 7
  last_leaf : Chip s (t m) 3 2 (f m) 7

theorem Loaded.hot (d : Loaded m s) : Hit s 1 0 7 := by
  rw [Hit,d.last]
  exact leaf d.last_leaf (by decide) d.head.ht d.head.top

theorem prepare (m : ℕ) : ∃ s, ExpansionPath (F m) s ∧ Loaded m s := by
  have len : (F m).values.length = t m + 1 := by rw [theta_width,t_eq]; omega
  have v : (word (F m)).row.value (t m) = 17 :=
    (column_rows theta_hit (Nat.le_refl m) (c:=10) (by decide) 0 0 (fun _ => le_rfl)).1
  have w : (word (F m)).row.value (g m) = 14 :=
    (column_rows theta_hit (Nat.le_refl m) (c:=9) (by decide) 0 0 (fun _ => le_rfl)).1
  obtain ⟨s,path,l,u,z⟩ := lower_last (F m) len (b:=14) (by decide) (by rw [v]; decide)
  have e := word_agrees (s:=F m) (t:=s) u
  have d (b) (a : b ≤ m) : g b < t m := by rw [g_eq,t_eq]; omega
  have h : t m = g m + 1 := by rw [t_eq,g_eq]; omega
  have back (b) (a : b ≤ m) := (packets a).2.2.1.keep e (d b a)
  refine ⟨s,path,by rw [l,Nat.add_sub_cancel],
    (packets (le_refl m)).1.keep e (by rw [t_eq]; omega),
    fun b a => (packets a).2.1.keep e (by rw [f_eq,t_eq]; omega),back,
    fun b a => (packets a.le).2.2.2.keep e (by rw [t_eq,t_eq]; omega),?_⟩
  rw [h]
  exact twin_chip (((e.1 _ (d m (le_refl m))).symm.trans w).trans
    (h ▸ z : (word s).row.value (g m+1) = 14).symm) (back _ (le_refl _))

#print axioms prepare

end Seed

end OneY.WeakTR
