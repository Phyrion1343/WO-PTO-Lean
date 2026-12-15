import OneYTruth.BareGap.Order

/-! A positive lowest-band edge survives between every pair of columns. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

open Price (old old_of_ge old_of_lt)
variable {n : ℕ} {D : Scores}

def Rail (n : ℕ) (D : Scores) := ∀ x y, x ≤ y → y < n → 0 < D 0 x y

theorem Rail.copy (h : Rail n D) {c u k j : ℕ}
    (q : Cut D r n c u k j) (pay : k = 0 → 0 < j) :
    Rail (n+(u-c)) (Scores.copy D c u k j) := by
  intro x y xy my
  have cu := q.lt
  have un := q.end_lt
  unfold Scores.copy
  by_cases yu : y < u
  · rw [Score.copy_internal yu]
    exact h _ _ xy (yu.trans un)
  have eq : y = old c u (y-(u-c)) := by rw [old_of_ge (by omega)]; omega
  rw [eq]
  by_cases xc : x < c
  · rw [← old_of_lt (u:=u) xc,Score.copy_old cu (by omega)]
    exact (h _ _ (by omega) (by omega)).trans_le Score.updated_ge
  by_cases xu : x < u
  · rw [Score.copy_cross cu (by omega) xu (by omega),Score.seam]
    refine lt_min (lt_min ?_ (h _ _ xu.le un)) ((h _ _ (by omega) (by omega)).trans_le Score.updated_ge)
    unfold Score.cap
    rcases Nat.eq_zero_or_pos k with e|p
    · subst k; exact pay rfl
    rw [if_pos p]
    exact h _ _ le_rfl un
  have e : x = old c u (x-(u-c)) := by rw [old_of_ge (by omega)]; omega
  rw [e,Score.copy_old cu (by omega)]
  exact (h _ _ (by omega) (by omega)).trans_le Score.updated_ge

theorem Batch.cut (B : Batch r m) (a : Request) (p : B.Allowed a) :
    Cut B.D r B.width (B.pos a.c) (B.pos a.u) a.k (B.cost a) :=
  ⟨B.valid.valid,p.1.2.2,B.slot p.1.2.1,p.2.1,B.paid _ p⟩

theorem track (r m t) : Rail (stage r m t).width (stage r m t).D := by
  induction t with
  | zero => exact fun _ _ _ _ => Nat.succ_pos _
  | succ t ih =>
    rw [stage_succ,Batch.next]
    split
    · next p =>
      refine ih.copy ((stage r m t).cut _ p) ?_
      intro e
      have := p.2.2
      rw [if_pos e] at this
      unfold Batch.cost
      omega
    exact ih

theorem born_le (x : Dot r m) (p : x.Alive t) : (stage r m t).pos x.name < (stage r m t).width :=
  (stage r m t).slot p

theorem pos_lt (p : x.Alive t) (q : y.Alive t) : x < y ↔
    (stage r m t).pos x.name < (stage r m t).pos y.name :=
  ⟨fun h => (lt_at p q h).2.2,fun h => ⟨t,p,q,h⟩⟩

theorem pos_le (p : x.Alive t) (q : y.Alive t) : x ≤ y ↔
    (stage r m t).pos x.name ≤ (stage r m t).pos y.name :=
  by rw [← not_lt, pos_lt q p, not_lt]

theorem first_batch (r m t : ℕ) {x : ℕ} (p : x < m) : x < (stage r m t).width :=
  (show x < (stage r m 0).width from p).trans_le (width_mono (Nat.zero_le t))

def original (r : ℕ) {x m : ℕ} (p : x < m) : Dot r m := ⟨x,0,p⟩

theorem top_batch (r m t : ℕ) (p : 0 < m) : (stage r m t).pos (m-1) = (stage r m t).width - 1 := by
  obtain ⟨e,v,h⟩ := prepare (r:=r) (m:=m) (Nat.zero_le t)
  rw [h (m-1) (by exact (show m-1 < m by omega))]
  exact v.last (by exact p)

theorem top_dot (x : Dot r m) (p : 0 < m) : x ≤ original r (show m-1 < m by omega) := by
  obtain ⟨t,h⟩ := x.born
  apply (pos_le (x:=x) (y:=original r (show m-1 < m by omega)) (t:=t) h (first_batch r m t (x:=m-1) (by omega))).mpr
  change _ ≤ (stage r m t).pos (m-1)
  rw [top_batch _ _ _ p]
  have := born_le x (t:=t) h
  omega

end OneY.PairPTO.Ribbon
