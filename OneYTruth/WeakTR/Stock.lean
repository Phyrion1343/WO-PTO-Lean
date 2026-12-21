import OneYTruth.WeakTR.Spine

/-! Unused triples placed immediately after a root. A further heat keeps every triple. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

def left (a i : ℕ) := a+3*i+1
def right (a i : ℕ) := left a i+1
def endAt (a i : ℕ) := left a i+2

structure Stock (s : ZeroY.Expr) (a H n : ℕ) : Prop where
  depth : 2 ≤ H
  size : a+3*n < s.values.length
  f : ∀ i, i < n → Chip s (left a i) (H+1) 2 a a
  g : ∀ i, i < n → Chip s (right a i) (H+1) 2 (left a i) a
  t : ∀ i, i < n → Chip s (endAt a i) 2 1 (right a i) a

structure Supply (s : ZeroY.Expr) (a H p n : ℕ) : Prop extends Hot s a H p, Stock s a H n where
  room : a+3*n < last s

theorem Loaded.supply (d : Loaded m s) : Supply s 7 2 (f m) m := by
  have l : 7+3*m < Seed.last s := by rw [Seed.last,d.last,t_eq]; omega
  refine ⟨d.heats,⟨le_rfl,by unfold Seed.last at l; omega,?_,?_,?_⟩,l⟩
  · intro i e; rw [show left 7 i = f i by rw [f_eq]; unfold left; omega]
    exact d.front _ e.le
  · intro i e; rw [show right 7 i = g i by rw [g_eq]; unfold right left; omega,
      show left 7 i = f i by rw [f_eq]; unfold left; omega]
    exact d.back _ e.le
  intro i e; rw [show right 7 i = g i by rw [g_eq]; unfold right left; omega,
    show endAt 7 i = t i by rw [t_eq]; unfold endAt left; omega]
  exact d.intact _ e

theorem Stock.keep (d : Stock s a H n) (e : Fixes s u x) (l : a+3*m < x)
    (r : m ≤ n) (b : a+3*m < u.values.length) : Stock u a H m := by
  refine ⟨d.depth,b,fun i v => (d.f i (v.trans_le r)).keep e ?_,
    fun i v => (d.g i (v.trans_le r)).keep e ?_,
    fun i v => (d.t i (v.trans_le r)).keep e ?_⟩
  all_goals simp only [right,endAt,left]; omega

theorem Supply.stock (d : Supply s a H p n) (l : b ≤ N) :
    Stock (expand s N) (d.root b) (H+b) n := by
  have move (i) : d.atCol b (left a i) = left (d.root b) i ∧
      d.atCol b (right a i) = right (d.root b) i ∧ d.atCol b (endAt a i) = endAt (d.root b) i := by
    rw [Hot.root,d.shift _ (show a ≤ left a i by unfold left; omega),
      d.shift _ (show a ≤ right a i by unfold right left; omega),
      d.shift _ (show a ≤ endAt a i by unfold endAt left; omega),d.shift _ le_rfl]
    unfold right endAt left; omega
  have room := d.room
  have e := d.in_range l d.room
  rw [d.shift _ (by omega)] at e
  refine ⟨d.depth.trans (Nat.le_add_right _ _),?_,?_,?_,?_⟩
  · rw [Hot.root,d.shift _ le_rfl]; omega
  · intro i v
    rw [← (move i).1]
    exact d.lifted (d.f i v) l (by unfold left; omega)
  · intro i v
    rw [← (move i).2.1,← (move i).1]
    exact d.lifted (d.g i v) l (by unfold right left; omega)
  intro i v
  rw [← (move i).2.2,← (move i).2.1]
  exact d.still (d.t i v) d.depth (by unfold endAt left; omega) (by unfold endAt left; omega) l

#print axioms Supply.stock

end Seed

end OneY.WeakTR
