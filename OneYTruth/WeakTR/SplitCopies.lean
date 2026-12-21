import OneYTruth.WeakTR.ExposureErase

/-! A row-zero split substitutes the consecutive copies of the final child for that child and leaves every other child fixed. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Second.substitute (d : Shape s) (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (N : ℕ) :
    ∀ y, y ∈ children (expand s N) a x ↔
      y < c ∧ y ∈ children s a x ∨ ∃ i, i ≤ N ∧ column h i c = y := by
  have paid := cut_left h
  have xc := q.right
  have ac := t.1.spine.lt.trans xc
  have first : column h 0 a = a := Cold.col_zero h a
  have first' : column h 0 x = x := Cold.col_zero h x
  intro y
  constructor
  · intro m
    rw [← first,← first'] at m
    rcases second_sources d t (xc.trans paid) m with ⟨z,w,e,r⟩|⟨_,e⟩
    · rw [Cold.col_zero] at r
      subst y
      rcases (q.is_final h t e w).eq_or_lt with rfl|v
      · exact .inr ⟨0,Nat.zero_le _,Cold.col_zero h _⟩
      exact .inl ⟨v,child_iff.mpr ⟨w.trans_le (Nat.sub_le _ _),e⟩⟩
    exact .inr e
  have put (i z) (l : i ≤ N) (v : z < last s) (e : Second s a x z) :
      column h i z ∈ children (expand s N) a x := by
    apply child_iff.mpr
    have at₁ := e.1.cold h (.inr rfl) l v
    rw [Cold.fixed h ac] at at₁
    refine ⟨Cold.fresh h l v,at₁,?_⟩
    rw [zero_parent l v,e.2,Option.map_some,Cold.fixed h xc]
  rintro (⟨v,e⟩|⟨i,l,rfl⟩)
  · simpa only [Cold.col_zero] using put 0 y (Nat.zero_le _) (v.trans paid) (child_iff.mp e).2
  exact put i c l paid q

#print axioms Second.substitute

end Seed

end OneY.WeakTR
