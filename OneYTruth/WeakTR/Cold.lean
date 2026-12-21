import OneYTruth.WeakTR.Terrace

/-! Uniform transport through any ordinary cut, including a cut on the bottom row. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {k c : ℕ}
namespace Cold
variable (h : Hit s 0 k c)
include h

theorem move (v : c ≤ x) : column h b x = x+b*(last s-c) := (cut h).parentCopy_bad b v

theorem fixed (v : x < c) : column h b x = x := (cut h).parentCopy_good b v

theorem mono (b) : StrictMono (column h b) :=
  fun _ _ d => RootIndexed.parentCopy_strict_mono _ b d

theorem col_zero (x) : column h 0 x = x := (cut h).parentCopy_zero _

theorem next (b) : column h (b+1) c = column h b (last s) := by
  have := cut_left h
  rw [move h le_rfl,move h this.le,Nat.succ_mul]
  omega

theorem inc : StrictMono (fun b => column h b c) := by
  apply strictMono_nat_of_lt_succ
  intro b
  rw [next]
  exact mono h b (cut_left h)

theorem fresh (l : b ≤ N) (v : x < last s) :
    column h b x < (expand s N).values.length := by
  rw [h.width]; exact column_lt h l v

theorem reaches (l : b < N) : column h b (last s) < (expand s N).values.length := by
  rw [← next]
  exact fresh h l (cut_left h)

theorem existsAt (l : b ≤ N) (d : y < last s ∨ y = last s ∧ b < N) :
    column h b y < (expand s N).values.length := by
  rcases d with d|⟨rfl,u⟩
  · exact fresh h l d
  exact reaches h u

theorem path (l : b ≤ N) (v : y < last s ∨ y = last s ∧ b < N ∧ i < k) :
    anc (expand s N) i (column h b x) (column h b y) ↔ anc s i x y := by
  let C := badAtTerminalContext (word s) h
  have f := existsAt h l (y:=y) (v.imp_right fun ⟨e,j,_⟩ => ⟨e,j⟩)
  have a : ∀ t, t < (expand s N).values.length →
      par (expand s N) i t = (C.row i).parent t :=
    fun _ g => (expandValues_parent_of_badRoot s.values s.legal N h.search 0 i g).trans
      (by simp only [expandedMountain,lt_self_iff_false,dif_neg,not_false_eq_true,if_true]; rfl)
  refine (ParentForest.ancestor_prefix_iff _ _ _ a f).trans ?_
  exact Blocks.term_path C b (v.imp_right (fun ⟨e,_,r⟩ => ⟨e.le,r⟩))

theorem link (d : anc s i x y) (l : b ≤ N) (v : y < last s) :
    anc (expand s N) i (column h b x) (column h b y) :=
  (path h l (.inl v)).mpr d

theorem span (lo : i < k) (d : b < j) (u : j ≤ N) :
    anc (expand s N) i (column h b c) (column h j c) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a : anc s k c (last s) := .direct h.1
    have w : anc (expand s N) i (column h j c) (column h (j+1) c) := by
      rw [next]
      exact (path h (by omega : j ≤ N) (.inr ⟨rfl,u,lo⟩)).mpr (down a lo.le)
    obtain rfl|g := (Nat.le_of_lt_succ d).eq_or_lt
    · exact w
    exact (ih g (by omega)).trans w

theorem profile (l : b ≤ N) (v : x < last s) :
    ht (expand s N) (column h b x) = ht s x ∧
    top (expand s N) (column h b x) = top s x :=
  ⟨column_height h l v,(column_rows h l v 1 0 (by simp)).1⟩

theorem allRows (d : full s x y) (l : b ≤ N) (v : y < last s) :
    full (expand s N) (column h b x) (column h b y) := by
  rw [full,(profile h l (d.lt.trans v)).1]
  exact link h d l v

#print axioms path
#print axioms span

end Cold

end Seed

end OneY.WeakTR
