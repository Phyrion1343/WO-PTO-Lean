import OneYTruth.WeakTR.CapTransfer

/-! A bottom-row cut can split a family only at a companion or at the old leaf itself. In both cases the terminal parent has first difference one. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Cap.split (d : Cap s x a) (h : Hit s 0 0 c) (v : x < last s)
    (l : a < c) (r : c ≤ x) :
    Cap s c a ∧ (c = x ∨
      par s 0 c = some a ∧ par s 0 x = some c ∧ 0 < ht s a) := by
  have k : anc s 0 c (last s) := .direct h.1
  refine ⟨d.interval k l r v,?_⟩
  rcases r.eq_or_lt with rfl|r
  · exact .inl rfl
  have u := between k r v
  obtain ⟨_,b,t⟩ := d.barrier u l
  refine .inr ⟨b,t,?_⟩
  rcases d.bottom with e|⟨_,_,_,_,j⟩
  · exact (l.ne (Option.some.inj (e.symm.trans t))).elim
  exact j

theorem Shape.one_step (d : Shape s) (h : Hit s 0 0 c) :
    ht s (last s) = 1 ∧ top s (last s) = 1 ∧ par s 0 (last s) = some c := by
  refine ⟨d.high h,?_,h.1⟩
  have l := lt_last (cut_left h)
  rcases d.tip _ (show last s < s.values.length by omega) with e|⟨p,k⟩
  · exact e
  have r := h.search.symm.trans (Hit.search (show Hit s 1 0 p from k.fires))
  cases r

theorem Cap.copy_back (d : Shape s) (h : Hit s 0 0 c) (l : b ≤ N)
    (v : x < last s) (a' : Cap (expand s N) (column h b x) y) :
    ∃ a, Cap s x a ∧ y = column h b a ∧
      (c ≤ a ∨ x < c ∨ (a < c ∧ Cap s c a ∧ (c = x ∨
        par s 0 c = some a ∧ par s 0 x = some c ∧ 0 < ht s a))) := by
  obtain ⟨a,t⟩ := d.prior_cap v ((Cold.profile h l v).2.symm.trans a'.profile.2.1)
  refine ⟨a,t,a'.owner (t.cold h (.inr rfl) l v),?_⟩
  by_cases q : c ≤ a
  · exact .inl q
  by_cases u : x < c
  · exact .inr (.inl u)
  exact .inr (.inr ⟨lt_of_not_ge q,t.split h v (lt_of_not_ge q) (le_of_not_gt u)⟩)

#print axioms Cap.copy_back
#print axioms Shape.one_step

end Seed

end OneY.WeakTR
