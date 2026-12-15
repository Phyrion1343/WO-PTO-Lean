import OneYTruth.BareGap.Ribbon

/-! Copying an edge to the old cut. The paying row itself is excluded. -/
namespace OneY.PairPTO.Ribbon
open Score (Root Full)
open Price (old old_of_lt old_of_ge old_lt old_cut old_strict)
variable {D E : Scores} {d n m i j k l x y z a b r c u : ℕ} {f : ℕ → ℕ}

variable {s : ℕ}

structure Cut (D : Scores) (s n c u k j : ℕ) : Prop where
  valid : Scores.Valid D s n
  lt : c < u
  end_lt : u < n
  band : k < s
  pays : j+1 ≤ D k c u

theorem Cut.low (q : Cut D s n c u k j) (l : i < k) :
    D i c u = D i c c :=
  (q.valid.allowed q.lt q.end_lt q.band q.pays i).1 l

theorem Cut.read (q : Cut D s n c u k j) (p : x < u)
    (t : r ≤ D i x u) (l : i < k ∨ i = k ∧ r ≤ j) :
    r ≤ Scores.copy D c u k j i x (old c u c) := by
  have v := q.valid.layer (show i < s by have := q.band; omega)
  have g := q.lt
  have m := q.end_lt
  unfold Scores.copy
  by_cases h : x < c
  · rw [← old_of_lt (u:=u) h,Score.copy_old g h.le,Score.updated_frozen h]
    have := v.same h g m
    rcases l with e | ⟨rfl,h⟩
    · have w := q.low e
      have := v.strict h (g.trans m)
      omega
    · have := q.pays
      omega
  have hx := Nat.le_of_not_gt h
  rcases l with e | ⟨rfl,h⟩
  · rw [v.copy_below g m hx p (le_refl _) e,v.updated_cut g m e (q.low e)]
    exact le_min t (t.trans (v.strict p m).le)
  · rw [Score.copy_pay g hx p (le_refl _)]
    exact le_min (le_min h t) (h.trans ((Nat.le_of_succ_le q.pays).trans (v.bound g m)))

theorem Cut.project (q : Cut D s n c u k j) (t : Pay D n i a x u)
    (l : i < k ∨ i = k ∧ D i a a ≤ j) :
    Pay (Scores.copy D c u k j) (n+(u-c)) i a x (old c u c) := by
  have ax := t.start.le
  have xu := t.lt
  have au := ax.trans_lt xu
  refine ⟨⟨ax,t.start.valid.trans_le (Nat.le_add_right _ _),?_⟩,
    (old_cut q.lt).symm ▸ xu,old_lt (q.lt.trans q.end_lt),?_⟩
  · rw [Scores.copy,Score.copy_internal xu,Score.copy_internal au,t.start.score]
  rw [show Scores.copy D c u k j i a a = D i a a from Score.copy_internal au]
  exact q.read xu t.grade l

theorem Cut.freeze (q : Cut D s n c u k j) (p : Pay D n k a x u)
    (l : D k a a ≤ j) : a < c := by
  have v := q.valid.layer q.band
  have ac := (p.last q.valid q.band).score
  have au := p.start.le.trans_lt p.lt
  have m := q.end_lt
  have g := q.lt
  have h := q.pays
  by_contra! w
  have := v.same_le w au.le m
  rcases w.eq_or_lt with e|e
  · subst c; omega
  have := v.strict e (au.trans m)
  omega

end OneY.PairPTO.Ribbon
