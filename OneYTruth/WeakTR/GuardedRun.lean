import OneYTruth.WeakTR.GuardedCopy

/-! Follow one selected copy through an arbitrary finite history. Removing a bare last item needs no information about the bad root. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem GuardedBlock.drop (d : GuardedBlock s a n) (v : a+n*3 < last s) :
    GuardedBlock (expand s 0) a n := by
  rcases Nat.eq_or_lt_of_le v with t|t
  · have e : (expand s 0).values.length = last s := by
      change (expandValues s.values s.legal 0).length = _
      rw [expandValues_zero,List.length_take]
      exact min_eq_left (Nat.sub_le _ _)
    exact ⟨d.toDormant.keep (frozen s 0) v e.ge,fun u => False.elim (by omega)⟩
  exact d.fixed t _

inductive Pass (n : ℕ) : ZeroY.Expr → ℕ → ZeroY.Expr → ℕ → Prop where
  | drop {s : ZeroY.Expr} {a : ℕ} (v : a+n*3 < last s) : Pass n s a (expand s 0) a
  | cold {s : ZeroY.Expr} {a k c b N : ℕ} (h : Hit s 0 k c) (r : top s c = 1 ∨ k = 0) (l : b ≤ N)
      (v : a+n*3 < last s) : Pass n s a (expand s N) (column h b a)
  | hot {s : ZeroY.Expr} {a c H p b N : ℕ} (h : Hot s c H p) (r : 2 ≤ H) (l : b ≤ N)
      (v : a+n*3 < last s) : Pass n s a (expand s N) (h.atCol b a)

inductive Track (n : ℕ) (s : ZeroY.Expr) (a : ℕ) : ZeroY.Expr → ℕ → Prop where
  | start : Track n s a s a
  | next {x y : ℕ} {u v : ZeroY.Expr} :
      Track n s a u x → Pass n u x v y → Track n s a v y

theorem Pass.sound (r : Pass n s a u x) (d : GuardedBlock s a n) :
    GuardedBlock u x n ∧ ExpansionPath s u ∧ ht s a ≤ ht u x := by
  cases r with
  | drop v =>
    exact ⟨d.drop v,.single s 0,((frozen s 0).height (show a < last s by omega)).le⟩
  | cold h p l v =>
    exact ⟨d.cold h p l v,.single s _,(Cold.profile h l (show a < last s by omega)).1.ge⟩
  | hot h k l v => exact ⟨d.hot h k l v,.single s _,h.deeper l (by omega)⟩

theorem Track.sound (r : Track n s a u x) (d : GuardedBlock s a n) :
    GuardedBlock u x n ∧ ExpansionPath s u ∧ ht s a ≤ ht u x := by
  induction r with
  | start => exact ⟨d,.refl _,le_rfl⟩
  | next _ p ih =>
    obtain ⟨m,h,k⟩ := p.sound ih.1
    exact ⟨m,ih.2.1.trans h,ih.2.2.trans k⟩

theorem active_after (v : n < m) (r : Track (n+1) (F m) 7 u x)
    (l : last u = x + (n+1)*3) :
    ExpansionPath (F m) u ∧ 2 ≤ ht u x ∧ Hit u 0 1 x ∧
      Hot (crop u (sndCol x n)) x (ht u x) (fstCol x n) := by
  obtain ⟨q,t,_⟩ := r.sound ((dormant m).guarded (Nat.succ_lt_succ v))
  have e : last u = endCol x n := by unfold endCol; omega
  exact ⟨t,q.tall,by rw [Hit,show u.values.length-1 = _ from e]
                     exact (q.packets n (Nat.lt_succ_self _)).pays,q.open_last.2.2⟩

#print axioms Track.sound
#print axioms active_after

end Seed

end OneY.WeakTR
