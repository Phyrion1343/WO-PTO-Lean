import OneYTruth.WeakTR.BottomExposure

/-! A larger exposure cost at row zero forces a sharp obstruction. A visible first chip has as its final second chip exactly the paid column. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem price_obstruction (d : Shape s) (h : Hit s 0 0 c)
    (g : y < last s) (u : a ≤ y) (l : b ≤ N) (t : top s y = 1)
    (r : priceIndex s a y < priceIndex (expand s N) (column h b a) (column h b y)) :
    ∃ z, Exposed s a y z ∧ Second s a z c ∧
      ∀ w, w ∈ children s a z → w ≤ c := by
  by_contra k
  refine r.not_ge (Finset.sup_le ?_)
  intro x m
  obtain ⟨v,p⟩ := visible_iff.mp m
  obtain ⟨i,z,_,w,e,rfl⟩ := zero_exposed d v g u l t p
  have z₀ : column h b a = column h i a := by
    obtain ⟨j,f,q,b',w',e',t',p'⟩ := zero_front d h v p.1
    obtain ⟨rfl,z'⟩ := source_pos h (u.trans_lt g) (p'.1.spine.lt.trans w') t'
    obtain ⟨rfl,k'⟩ := source_pos h w w' e'
    rcases k' with k'|rfl
    · have m' := e.1.1.spine.lt.trans k'
      exact ((cut h).parentCopy_good _ m').trans ((cut h).parentCopy_good _ m').symm
    exact t'
  rw [z₀]
  have ne : ¬Second s a z c := by
    intro f
    apply k
    refine ⟨z,e,f,?_⟩
    intro j hj
    obtain ⟨l₁,l₂⟩ := child_iff.mp hj
    have pj : j < last s := by
      have ne : j ≠ last s := fun he =>
        (by decide : (2:ℕ) ≠ 1) (l₂.1.profile.2.1.symm.trans (he.symm ▸ (d.one_step h).2.1))
      unfold last at *; omega
    exact f.is_final h e.1 l₂ pj
  exact (Nat.succ_le_succ (stock_zero d e.1 w ne)).trans
    (visible_le (w.trans_le (Nat.sub_le _ _)) e)

#print axioms price_obstruction

end Seed

end OneY.WeakTR
