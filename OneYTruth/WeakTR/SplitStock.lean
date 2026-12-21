import OneYTruth.WeakTR.BottomSource

/-! When a second chip is copied by itself, only its own first chip gains children. The newly inserted children form a single terminal segment. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {h : Hit s 0 0 c}

theorem Second.crossed (d : Second s a x y)
    (h : Hit s 0 0 c) (v : y < last s) (l : x < c) (u : c ≤ y) :
    c = y := by
  rcases u.eq_or_lt with rfl|w
  · rfl
  have b := between (show anc s 0 c (last s) from .direct h.1) w v
  exact (no_through d.2 l b).elim

theorem second_sources (d : Shape s) (t : Front s a x)
    (j : x < last s)
    (m : y ∈ children (expand s N) (column h b a) (column h b x)) :
    (∃ z, z < last s ∧ Second s a x z ∧ column h b z = y) ∨
    (Second s a x c ∧ ∃ i, i ≤ N ∧ column h i c = y) := by
  obtain ⟨z,i,w,e,rfl,g,u⟩ := Second.of_bottom d j t m
  rcases g with g|rfl
  · rcases lt_or_ge z c with k|k
    · exact .inl ⟨z,w,e,((cut h).parentCopy_good _ k).trans
        ((cut h).parentCopy_good _ k).symm⟩
    obtain rfl := e.crossed h w g k
    exact .inr ⟨e,i,u,rfl⟩
  exact .inl ⟨z,w,e,rfl⟩

theorem stock_zero (d : Shape s) (t : Front s a x) (j : x < last s)
    (q : ¬Second s a x c) :
    (children (expand s N) (column h b a) (column h b x)).card ≤ (children s a x).card := by
  suffices children (expand s N) (column h b a) (column h b x) ⊆
      (children s a x).image (column h b) from
    (Finset.card_le_card this).trans Finset.card_image_le
  intro y m
  obtain ⟨z,w,e,g⟩ := (second_sources d t j m).resolve_right fun p => q p.1
  exact Finset.mem_image.mpr ⟨z,child_iff.mpr ⟨w.trans_le (Nat.sub_le _ _),e⟩,g⟩

#print axioms stock_zero

end Seed

end OneY.WeakTR
