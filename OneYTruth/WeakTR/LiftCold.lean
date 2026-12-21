import OneYTruth.WeakTR.LiftCoherence

/-! A simultaneous ordinary cut at corresponding rows preserves the full paired relation, including the bounds on hidden origins. -/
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

omit d in
theorem external_cold (h : Hit s 0 k c) (l : a ≤ c) (e : ExternalBelow s a H y)
    (w : y < last s) (t : j ≤ N) :
    ExternalBelow (expand s N) a H (column h j y) := by
  intro i z r p
  obtain ⟨x,u,rfl⟩ := Origin.regress h t w p
  have k₀ := e i x r u
  rwa [Cold.fixed h (k₀.trans_le l)]

theorem ordinary (h : Hit s 0 k c) (q : Hit u 0 (levelAt s u b H c k) (c+b)) (l : a ≤ c)
    (N : ℕ) : Paired (expand s N) (expand u N) a b H := by
  have t₀ := cut_left h
  have e : last s < s.values.length := by unfold last at *;omega
  have m₀ := d.end_eq e
  refine ⟨⟨⟨by rw [h.width]; unfold last at *;omega,d.after_width h q l N,?_,?_,?_,?_⟩,
      ?_⟩,d.positive,?_⟩
  · intro x v w
    obtain ⟨j,y,r,z,rfl⟩ := old_column h w
    exact (d.cold_sizes h q l ((col_bound h l j y).mp v) z r).2.2
  · intro x v w
    obtain ⟨j,y,r,z,rfl⟩ := old_column h w
    have a₀ := (col_bound h l j y).mp v
    obtain ⟨i₀,i₁,_⟩ := d.cold_sizes h q l a₀ z r
    rw [i₀,i₁]
    exact d.rise y a₀ (z.trans e)
  · intro x v w i
    obtain ⟨j,y,r,z,rfl⟩ := old_column h w
    have a₀ := (col_bound h l j y).mp v
    obtain ⟨i₀,i₁,_⟩ := d.cold_sizes h q l a₀ z r
    have δ : levelAt (expand s N) (expand u N) b H (column h j y) i =
        levelAt s u b H y i := by unfold levelAt;rw [i₀,i₁]
    rw [δ,← d.column_eq h q l]
    exact d.cold_parent h q l a₀ z r i
  · apply propagate
    intro x y v w p
    have m := v.trans (show anc (expand s N) H x y from .direct p).lt.le
    obtain ⟨j,z,r,g,rfl⟩ := old_column h w
    have a₀ := (col_bound h l j z).mp m
    rw [d.cold_mark h q l a₀ g r]
    exact d.cold_mark_edge h q l a₀ g r v p
  · intro x v w m
    obtain ⟨j,y,r,z,rfl⟩ := old_column h w
    have a₀ := (col_bound h l j y).mp v
    exact external_cold h l (d.outside _ a₀ (z.trans e) ((d.cold_mark h q l a₀ z r).mp m)) z r
  intro x v w m
  obtain ⟨j,y,r,z,rfl⟩ := old_column h w
  have a₀ := (col_bound h l j y).mp v
  rw [← d.column_eq h q l]
  exact external_cold q (Nat.add_le_add_right l b)
    (d.hidden _ a₀ (z.trans e) ((d.cold_mark h q l a₀ z r).mp m)) (by omega) r

#print axioms ordinary
end Paired

end Seed

end OneY.WeakTR
