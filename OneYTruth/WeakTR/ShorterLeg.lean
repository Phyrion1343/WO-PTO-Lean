import OneYTruth.WeakTR.ShorterMap

/-! The bottom seam and every higher leg inside the ordinary suffix agree with the immediately smaller copy count. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Cold
variable (h : Hit s 0 k c)
include h

theorem short_seam (l : b < N) (r : i < k) :
    par (expand s N) i (column h (b+1) c) =
      (par s i (last s)).map (column h b) := by
  rw [next]
  have w := reaches h l
  rw [move h (cut_left h).le] at w ⊢
  exact (expandValues_parent_of_badRoot _ _ N h.search 0 i w).trans
    (badAtTerminal_seam_parent_below _ h r b)

theorem short_leg (v : c ≤ y) (w : y < (expand s N).values.length)
    (e : y ≠ c ∨ k ≤ i) :
    ∃ (p : Option ℕ) (b : ℕ), par (expand s N) i y = p.map (column h b) ∧
      par (expand s (N+1)) i (y+(last s-c)) = p.map (column h (b+1)) := by
  obtain ⟨b,x,l,u,g,rfl⟩ := cover_suffix h v w
  have l' := Nat.succ_le_succ l
  have t := (translated h u g l).1
  rw [← t]
  by_cases r : x = c
  · subst x
    rcases lt_or_ge i k with u₀|k₀
    · cases b with
      | zero =>
        rw [col_zero] at e
        exact (e.elim (fun q => q rfl) u₀.not_ge).elim
      | succ b => exact ⟨_,b,short_seam h l u₀,short_seam h l' u₀⟩
    exact ⟨_,b,(column_rows h l g 0 i (fun _ => k₀)).2,
      (column_rows h l' g 0 i (fun _ => k₀)).2⟩
  exact ⟨_,b,leg h l g (.inl r) i,leg h l' g (.inl r) i⟩

#print axioms short_leg
end Cold

end Seed

end OneY.WeakTR
