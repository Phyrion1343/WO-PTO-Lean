import OneYTruth.BareGap.ReflectFull

/-! An incoming missing full edge on a lower band cannot appear after the cut. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}


variable {k : ℕ}
open OneY.PairPTO.Price (old old_of_lt)
open OneY.PairPTO.Score (copy_internal updated_frozen)
theorem Cut.reflectLow {D : OneY.PairPTO.Scores} {s n x c u : ℕ}
    (q : Cut D s n c u i j) (l : k < i) (p : x < u)
    (e : D k x x ≤ OneY.PairPTO.Scores.copy D c u i j k x (old c u c)) :
    D k x x ≤ D k x u := by
  have v := q.valid.layer (l.trans q.band)
  unfold OneY.PairPTO.Scores.copy at e
  by_cases h : x < c
  · rw [← old_of_lt (u:=u) h,OneY.PairPTO.Score.copy_old q.lt h.le,updated_frozen h,old_of_lt h] at e
    exact (v.row_iff h.le q.lt.le q.end_lt (e.trans
      ((v.strict h (q.lt.trans q.end_lt)).le.trans (q.low l).ge))).mp e
  rw [v.copy_below q.lt q.end_lt (le_of_not_gt h) p le_rfl l] at e
  exact e.trans (min_le_left _ _)

theorem Event.back (h : Event t i c u) (hx : x.Alive t) (p : x < u) (l : j < i)
    (e : Line j (h.map x) (h.map x) c) : Line j x x u := by
  have hc : c.Alive t := h.ok.1.1
  have hu : u.Alive t := h.ok.1.2.1
  have d := aligned e (h.live hx p) (hc.mono (Nat.le_succ _))
  rw [h.col hx p] at d
  unfold Dot.atCol at d
  rw [h.table,Batch.pos_old _ _ h.ok hc] at d
  have z := (pos_lt hx hu).mp p
  simp only [Batch.fire,OneY.PairPTO.Scores.copy,req] at d
  rw [copy_internal z] at d
  exact full_of_score e.shape.1 hx hu p (((stage r m t).cut _ h.ok).reflectLow l z d)

end OneY.PairPTO.Ribbon
