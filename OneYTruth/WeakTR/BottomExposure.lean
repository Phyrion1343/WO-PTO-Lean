import OneYTruth.WeakTR.SplitStock

/-! Every first chip seen after a row-zero split was already seen from the original sender. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {h : Hit s 0 0 c}

theorem zero_exposed (d : Shape s) (v : x < (expand s N).values.length)
    (g : y < last s) (u : a ≤ y) (l : b ≤ N) (t : top s y = 1)
    (p : Exposed (expand s N) (column h b a) (column h b y) x) :
    ∃ i z, i ≤ N ∧ z < last s ∧ Exposed s a y z ∧ column h i z = x := by
  obtain ⟨i,z,q,e,w,rfl,m,f⟩ := zero_front d h v p.1
  obtain ⟨rfl,k⟩ := source_pos h (u.trans_lt g) (f.1.spine.lt.trans w) m
  refine ⟨i,z,e,w,⟨f,?_⟩,rfl⟩
  rcases lt_trichotomy y z with r|rfl|r
  · exact .inl r
  · exact ((by decide : (2:ℕ) ≠ 1) (f.1.profile.2.1.symm.trans t)).elim
  right
  by_cases j : z < c
  · have z₀ : column h i z = z := (cut h).parentCopy_good _ j
    have e' : z < column h b y := by
      unfold column
      rcases lt_or_ge y c with h₁|h₁
      · rwa [(cut h).parentCopy_good _ h₁]
      rw [(cut h).parentCopy_bad _ h₁]
      omega
    rw [z₀] at p
    have q := p.2.resolve_left e'.not_gt
    have le : y ≤ column h b y := by
      unfold column
      rcases lt_or_ge y c with h₁|h₁
      · rw [(cut h).parentCopy_good _ h₁]
      rw [(cut h).parentCopy_bad _ h₁]
      omega
    refine (keep_anc (frozen s N) g).mpr ?_
    rcases le.eq_or_lt with le|le
    · rwa [← le] at q
    exact between q r le
  have paid : anc s 0 c (last s) := .direct h.1
  rcases k with k|rfl
  · have a' := (f.1.split h w k (le_of_not_gt j)).2
    have eq : c = z := a'.resolve_right fun m =>
      k.ne (Option.some.inj (f.2.symm.trans m.2.1))
    exact between (eq ▸ paid) r g
  have mono : StrictMono (column h b) := fun _ _ k => RootIndexed.parentCopy_strict_mono _ _ k
  exact cold_back h N b z y (le_of_not_gt j) g.le (by rw [h.width];exact column_lt h l g)
    (p.2.resolve_left (mono r).not_gt)

#print axioms zero_exposed

end Seed

end OneY.WeakTR
