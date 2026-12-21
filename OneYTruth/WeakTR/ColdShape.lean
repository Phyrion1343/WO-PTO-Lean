import OneYTruth.WeakTR.CapCopies

/-! A positive parent at a copied seam comes from the previous terminal below the paid row, and from the old head otherwise. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Shape.read (d : Shape s) (r : 0 < i) (v : x < s.values.length)
    (b : ∀ y, y < x → top u (f y) = top s y)
    (t : (par s i x).map f = some y) : top u y = 1 := by
  obtain ⟨z,e,rfl⟩ := Option.map_eq_some_iff.mp t
  exact (b _ (show anc s i z x from .direct e).lt).trans (d.target _ _ _ r v e)

theorem Shape.prefix (d : Shape s) (u₀ : Fixes s u n) (v : u.values.length ≤ n)
    (p : n ≤ s.values.length) : Shape u := by
  constructor
  · intro x l
    have l' := l.trans_le v
    rcases d.tip _ (l'.trans_le p) with q|⟨a,q⟩
    · exact .inl ((u₀.topValue l').symm.trans q)
    right
    refine ⟨a,(q.copy (carry_fixed u₀) l' ?_)⟩
    intro h g
    have t : anc s 0 a x := .direct g.bottom
    exact ⟨(u₀.height (t.lt.trans l')).symm.trans h,g.keep u₀ l'⟩
  intro i x y r w e
  have z : par s i x = some y := ((u₀.rows i).2 _ (w.trans_le v)).trans e
  have q : anc s i y x := .direct z
  exact (u₀.topValue (q.lt.trans (w.trans_le v))).symm.trans (d.target _ _ _ r
    (w.trans_le (v.trans p)) z)

theorem Shape.cold (d : Shape s) (h : Hit s 0 k c) (p : top s c = 1 ∨ k = 0)
    (N : ℕ) : Shape (expand s N) := by
  have len : last s < s.values.length := by have := lt_last (cut_left h); omega
  constructor
  · intro y w
    obtain ⟨b,x,l,v,rfl⟩ := old_column h w
    rcases d.tip _ (by omega : x < s.values.length) with q|⟨a,q⟩
    · exact .inl ((Cold.profile h l v).2.trans q)
    exact .inr ⟨_,q.cold h p l v⟩
  intro i y z r w e
  obtain ⟨b,x,l,v,rfl⟩ := old_column h w
  have q : par (expand s N) i (column h b x) = (par s i x).map (column h b) →
      top (expand s N) z = 1 := fun t =>
    d.read r (v.trans len) (fun _ j => (Cold.profile h l (j.trans v)).2) (t.symm.trans e)
  by_cases m : x = c
  case neg => exact q (Cold.leg h l v (.inl m) i)
  subst x
  rcases le_or_gt k i with f|f
  · exact q (column_rows h l v 0 i (fun _ => f)).2
  cases b with
  | zero =>
    rw [Cold.col_zero] at e
    have z₀ : par s i c = some z := (((frozen s N).rows i).2 _ v).trans e
    have u : anc s i z c := .direct z₀
    exact ((frozen s N).topValue (u.lt.trans v)).symm.trans (d.target _ _ _ r (v.trans len) z₀)
  | succ b =>
    rw [Cold.next,Cold.move h v.le] at e w
    have t := (expandValues_parent_of_badRoot s.values s.legal N h.search 0 i w).trans
      (badAtTerminal_seam_parent_below _ h f b)
    exact d.read (f:=column h b) r len
      (fun y j => (Cold.profile h (by omega : b ≤ N) j).2) (t.symm.trans e)

#print axioms Shape.cold

end Seed

end OneY.WeakTR
