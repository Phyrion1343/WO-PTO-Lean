import OneY.PairPTO.SparseEmbedding

/-!
# The marked finite pattern Q

The largest layer index is r, so there are r+1 layers. The positions
are t₀,...,t_{N-1}, y, u, v with y at N. Up through u the lower layers
carry all diagonal roots and the top layer all strictly earlier roots.
The only sender to v is u, with a diagonal root at every layer.

Repeated reflection at the public seed builds the complete pattern.
Each step uses the already verified reflection of the full finite input.
In particular the lower-layer root on the moving copy of u is allowed
to move with it.
-/

namespace OneY.PairPTO.Q

open Sparse

variable {r N i x y : Nat} {X : Type} {L : X → X → Prop}

/-- A prefix of m auxiliary points followed by the public seed.
Only strict pairs inside the finite width and layers through r are read. -/
def pattern (r m : Nat) : Prices := fun i x y =>
  if y ≤ m then (if i < r then x+1 else x) else if x = m then x+1 else 0

def seed (r N : Nat) : Prices := pattern r (N+1)

private theorem pattern_bound {m : Nat} : pattern r m i x y ≤ x+1 := by
  unfold pattern
  split <;> split <;> omega

theorem seed_bound {r N : Nat} : ∀ {i x y}, i < r+1 → x < y → y < N+3 →
    seed r N i x y ≤ x+1 :=
  fun _ _ _ => pattern_bound

/-- One more point between the old prefix and the public left seed. -/
private theorem step_bound {m : Nat} (hi : i < r+1) (xy : x < y) (hy : y < m+3) :
    pattern r (m+1) i x y ≤ Sparse.copy (pattern r m) m (m+1) r m i x y := by
  by_cases before : y < m+1
  · rw [Sparse.copy, if_pos before]
    simp only [pattern, if_pos (by omega : y ≤ m+1), if_pos (by omega : y ≤ m)]
    exact Nat.le_refl _
  rw [Sparse.copy, if_neg before, show m+1-m = 1 by omega]
  by_cases cut : y = m+1
  · subst y
    simp only [pattern, if_pos (Nat.le_refl _), if_neg (by omega : ¬m+1 ≤ m),
      Nat.add_sub_cancel]
    by_cases old : x < m
    · rw [if_pos (Or.inl old), if_pos old]
      apply Nat.le_trans _ (Nat.le_max_left _ _)
      unfold Price.liftPrice
      split <;> split <;> omega
    · have same : x = m := by omega
      subst x
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      simp only [xy, and_self, ↓reduceIte]
      by_cases low : i < r
      · simp only [if_pos low]
        omega
      · simp only [if_neg low, if_pos (by omega : i = r)]
        omega
  · have last : y = m+2 := by omega
    subst y
    unfold pattern
    rw [if_neg (by omega : ¬m+2 ≤ m+1)]
    by_cases endpt : x = m+1
    · subst x
      apply Nat.le_trans _ (Nat.le_max_left _ _)
      rw [if_pos rfl, if_pos (Or.inr (Nat.le_refl _)), if_neg (by omega : ¬m+1 < m)]
      rw [show m+2-1=m+1 by omega, Nat.add_sub_cancel,
        if_neg (by omega : ¬m+1 ≤ m), if_pos rfl]
      unfold Price.liftPrice
      split <;> omega
    · rw [if_neg endpt]
      exact Nat.zero_le _

theorem pattern_maps (W : Pair (r+1) L) (tr : ∀ {x y z}, L x y → L y z → L x z)
    (m : Nat) : ∃ f, Maps W (m+2) (pattern r m) f ∧ f m = W.left ∧ f (m+1) = W.right := by
  induction m with
  | zero =>
    let a := Assignment.seed W
    refine ⟨a.label, ⟨a.maps.ordered, ?_⟩, rfl, rfl⟩
    intro i p x y hi xy hy hp
    exact a.maps.positive hi xy hy (Nat.le_trans hp pattern_bound)
  | succ m ih =>
    obtain ⟨f, model, left, right⟩ := ih
    have pay : m+1 ≤ pattern r m r m (m+1) := by
      rw [pattern, if_neg (by omega : ¬m+1 ≤ m), if_pos rfl]
      exact Nat.le_refl _
    obtain ⟨g, ext, fixed⟩ := model.extend tr (fun _ _ _ => pattern_bound)
      (Nat.lt_succ_self m) (Nat.lt_succ_self _) (Nat.lt_succ_self r) pay
    rw [show m+1-m = 1 by omega] at ext
    refine ⟨g, ⟨ext.ordered, ?_⟩, ?_, ?_⟩
    · intro i p x y hi xy hy hp
      exact ext.positive hi xy hy (Nat.le_trans hp (step_bound hi xy hy))
    · have h := fixed m
      rw [Price.old_cut (Nat.lt_succ_self _)] at h
      exact h.trans left
    · have h := fixed (m+1)
      rw [Price.old_of_ge (Nat.le_succ _), show m+1-m = 1 by omega] at h
      exact h.trans right

theorem seed_maps (W : Pair (r+1) L) (tr : ∀ {x y z}, L x y → L y z → L x z) (N : Nat) :
    ∃ f, Maps W (N+3) (seed r N) f ∧ L (f N) W.left := by
  obtain ⟨f, maps, left, _⟩ := pattern_maps W tr (N+1)
  refine ⟨f, maps, ?_⟩
  rw [← left]
  exact maps.ordered (Nat.lt_succ_self _) (by omega)

end OneY.PairPTO.Q
