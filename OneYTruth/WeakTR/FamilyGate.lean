import OneYTruth.WeakTR.ExposureDrop

/-! Recognition of the only ordinary cut where the number of second chips at an existing first chip may increase. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def Splits (s : ZeroY.Expr) (c : ℕ) :=
  ∃ a x, Front s a x ∧ Second s a x c

theorem Second.first (d : Second s a x y) (t : Cap s x a) :
    Front s a x := ⟨t,(t.companion d.1 (.direct d.2)).1⟩

theorem Second.right (d : Second s a x y) : x < y :=
  (show anc s 0 x y from .direct d.2).lt

theorem Front.sibling (d : Front s a x) (t : Front s a y) :
    ¬anc s 0 x y := d.1.other t.2

theorem Splits.height (d : Splits s c) :
    ∃ a x, Front s a x ∧ Second s a x c ∧ 0 < ht s a ∧
      ht s c = ht s x ∧ 1 < ht s c := by
  obtain ⟨a,x,p,q⟩ := d
  have m : 0 < ht s a := by
    rcases q.1.bottom with b|⟨_,_,_,_,b⟩
    · exact (p.1.spine.lt.ne (Option.some.inj (b.symm.trans q.2))).elim
    exact b
  exact ⟨a,x,p,q,m,q.1.tall.trans p.1.tall.symm,q.1.tall.symm ▸ Nat.succ_lt_succ m⟩

theorem Second.is_final (h : Hit s 0 0 c)
    (v : Second s a x c) (f : Front s a x)
    (e : Second s a x y) (u : y < last s) : y ≤ c := by
  by_contra! l
  have g := between (show anc s 0 c (last s) from .direct h.1) l u
  exact f.1.no_three v.1 e.1 (.direct v.2) g

#print axioms Splits.height
#print axioms Second.is_final

end Seed

end OneY.WeakTR
