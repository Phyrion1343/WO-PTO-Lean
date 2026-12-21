import OneYTruth.WeakTR.DormantTransfer

/-! Convexity of the bottom forest keeps a genuine last-column cut outside any unused initial run. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem bottom_between (h : anc s 0 x z) (l : x < y) (r : y < z) : anc s 0 x y := by
  have t : linearForest.Ancestor y z :=
    ParentForest.ancestor_of_zeroY (ZeroY.linearParent_ancestor_of_lt r)
  let W := (word s).row
  change W.forest.Ancestor x z at h
  change W.forest.Ancestor x y
  refine ParentForest.ancestor_between_selected linearForest W.forest W.value ?_ h t l
  intro i
  change _ = restrictedParent linearForest W.value i
  apply ZeroY.Forest.greatestBelow?_congr
  intro p _
  have v : 0 < W.value p := (word s).positive _
  simp [v]

def Sealed (s : ZeroY.Expr) (a n : ℕ) :=
  ∀ x, a < x → x ≤ a+n*3 → ¬ anc s 0 x (a+n*3+1)

theorem sealed_of_parent (q : par s 0 (a+n*3+1) = some p) (r : p ≤ a) :
    Sealed s a n := fun _ l _ => no_through q (r.trans_lt l)

theorem Dormant.sealed_earlier (d : Dormant s a n) (r : m < n) :
    Sealed s a m := by
  have l : a+m*3+1 = fstCol a m := by unfold fstCol; omega
  apply sealed_of_parent (p:=a) _ le_rfl
  rw [l]
  exact (d.packets m r).first.bottom

theorem Sealed.guard (t : Sealed s a n) (h : anc s 0 c y) (v : a+n*3 < y) :
    c ≤ a ∨ a+n*3 < c := by
  by_contra! l
  apply t c l.1 l.2
  rcases Nat.eq_or_lt_of_le v with e | e
  · rw [show a+n*3+1 = y from e]; exact h
  exact bottom_between h (by omega) e

theorem Sealed.cold (t : Sealed s a n) (h : Hit s 0 k c) (v : a+n*3 < last s) :
    c ≤ a ∨ a+n*3 < c :=
  t.guard (down (.direct h.1 : anc s k c (last s)) (Nat.zero_le _)) v

theorem Sealed.hot (t : Sealed s a n) (h : Hot s c H p) (v : a+n*3 < last s) :
    c ≤ a ∨ a+n*3 < c :=
  t.guard (down (h.leaf.above h.base h.pos) (Nat.zero_le _)) v

#print axioms Sealed.cold
#print axioms Sealed.hot

end Seed

end OneY.WeakTR
