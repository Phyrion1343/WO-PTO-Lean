import OneYTruth.WeakTR.VirtualHead

/-! One ordinary copy acts on the closed interval, with the old terminal retained below the paid row. -/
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

theorem strip (n : ℕ) (l : column h n c ≤ y) (v : y ≤ finish h n) :
    ∃ x, c ≤ x ∧ x ≤ last s ∧ column h n x = y := by
  rw [move h le_rfl] at l
  rw [finish,move h (cut_left h).le] at v
  refine ⟨y - n * (last s - c), by omega, by omega, ?_⟩
  rw [move h (by omega : c ≤ y - n * (last s - c))]
  omega

theorem reads (n : ℕ) (v : x ≤ last s) (a : x ≠ c ∨ k ≤ i) :
    frame h n i (column h n x) = (par s i x).map (column h n) := by
  rcases v.eq_or_lt with rfl|l
  · exact virtual h n i
  rw [read_inside h le_rfl l]
  rcases a with a|a
  · exact leg h le_rfl l (.inl a) i
  exact (column_rows h le_rfl l 0 i (fun _ => a)).2

theorem copy (n i : ℕ) (l : column h n c ≤ y) (v : y ≤ finish h n)
    (a : y ≠ column h n c ∨ k ≤ i) :
    let g := place (column h n c) (finish h n)
    frame h (n+1) i (g y) = (frame h n i y).map g := by
  obtain ⟨x,_,w,rfl⟩ := strip h n l v
  have a' := a.imp_left (fun t e => t (congrArg (column h n) e))
  dsimp only
  rw [place_column,reads h (n+1) w a',reads h n w a',Option.map_map]
  congr 1
  funext z
  exact (place_column h n z).symm

theorem pay (n : ℕ) : frame h n k (finish h n) = some (column h n c) := by
  rw [virtual, show par s k (last s) = some c from h.1]
  rfl

#print axioms copy
end Cold

end Seed

end OneY.WeakTR
