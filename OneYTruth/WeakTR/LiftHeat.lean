import OneYTruth.WeakTR.LiftExternal

/-! Stability through an arbitrary second extraction at an internal owner of positive height. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

variable {L M : ℕ}

theorem positive_lift (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (N : ℕ) : Paired (expand s N) (expand u N) a b H := by
  have t := h.lt
  have end₀ := d.end_eq (by unfold last at *;omega)
  refine ⟨⟨⟨by rw [h.hit.width]; unfold last at *;omega,
    d.after_width h.hit q.hit l N,?_,?_,?_,?_⟩,?_⟩,d.positive,?_⟩
  · intro x v w
    obtain ⟨j,y,r,z,rfl⟩ := old_column h.hit w
    exact (d.hot_size h q l ((col_bound h.hit l j y).mp v) z r).1
  · intro x v w
    obtain ⟨j,y,r,z,rfl⟩ := old_column h.hit w
    have a₀ := (col_bound h.hit l j y).mp v
    obtain ⟨_,k₀,g₀,u₀⟩ := d.hot_size h q l a₀ z r
    rcases k₀.eq_or_lt with e|e
    · exact .inl e.symm
    exact .inr (u₀ (g₀.mp e))
  · intro x v w i
    obtain ⟨j,y,r,z,rfl⟩ := old_column h.hit w
    have a₀ := (col_bound h.hit l j y).mp v
    have g := d.hot_level h q l a₀ z r
    change localRef (a+b) (par (expand u N) (levelAt _ _ _ _ (h.atCol j y) i)
      (h.atCol j y+b)) = _
    rw [g,← show q.atCol j (y+b) = h.atCol j y+b from d.column_eq h.hit q.hit l j y]
    exact d.hot_parent h q l a₀ z r i
  · apply propagate
    intro x y v w p
    have m := v.trans (show anc (expand s N) H x y from .direct p).lt.le
    obtain ⟨j,z,r,g,rfl⟩ := old_column h.hit w
    have a₀ := (col_bound h.hit l j z).mp m
    exact (d.hot_mark_edge h q l a₀ g r v p).trans (d.hot_mark h q l a₀ g r).symm
  · intro x v w m
    obtain ⟨j,y,r,z,rfl⟩ := old_column h.hit w
    exact (d.both_external h q l ((col_bound h.hit l j y).mp v) z r m).1
  intro x v w m
  obtain ⟨j,y,r,z,rfl⟩ := old_column h.hit w
  exact (d.both_external h q l ((col_bound h.hit l j y).mp v) z r m).2

#print axioms positive_lift
end Paired

end Seed

end OneY.WeakTR
