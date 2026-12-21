import OneYTruth.WeakTR.LiftAnc

/-! Marked columns have their row immediately below the omitted position rooted strictly outside the active suffix. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def ExternalBelow (s : ZeroY.Expr) (a H x : ℕ) :=
  ∀ i z, i < H → Origin s i z x → z < a

structure Aligned (s u : ZeroY.Expr) (a b H : ℕ) : Prop extends LiftTail s u a b H where
  outside : ∀ x, a ≤ x → x < s.values.length → marked s u b x → ExternalBelow s a H x

theorem Hot.align_tail (d : Hot s c H p) (N : ℕ) :
    Aligned (expand s N) (expand s (N+1)) c (last s-c) H := by
  refine ⟨d.lifted_tail N,?_⟩
  intro x l v g i z r k
  have t := (d.marked_origin l v).mp g
  exact (k.earlier t r).lt (r.trans_eq t.1.symm)

theorem LiftTail.bounds (d : LiftTail s u a b H) (l : a ≤ x) (v : x < s.values.length)
    (q : marked s u b x) : H ≤ ht s x ∧ ht u (x+b) = ht s x+1 :=
  (d.rise x l v).resolve_left (fun t => (show ht s x < ht u (x+b) from q).ne t.symm)

theorem Aligned.tall (d : Aligned s u a b H) (l : a ≤ x) (v : y < s.values.length)
    (w : full s x y) (q : marked s u b y) : H ≤ ht s x := by
  exact le_of_not_gt (fun m => l.not_gt
    (d.outside y (l.trans w.lt.le) v q _ _ m ⟨rfl,.inr w⟩))

theorem Aligned.same (d : Aligned s u a b H) (l : a ≤ x) (v : y < s.values.length)
    (w : full s x y) : marked s u b x ↔ marked s u b y := by
  rcases lt_or_ge (ht s x) H with g|g
  · exact iff_of_false (fun q => g.not_ge (d.bounds l (w.lt.trans v) q).1)
      (fun q => g.not_ge (d.tall l v w q))
  exact d.uniform _ _ l v (down w g)

#print axioms Hot.align_tail
#print axioms Aligned.same

end Seed

end OneY.WeakTR
