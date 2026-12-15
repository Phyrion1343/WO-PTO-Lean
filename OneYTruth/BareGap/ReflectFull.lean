import OneYTruth.BareGap.Depth

/-! Reflection of full edges on old and copied columns. The numerical threshold itself may increase. -/
namespace OneY.PairPTO.Ribbon
open OneY.PairPTO

variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}


open OneY.PairPTO.Price (old old_of_lt old_of_ge)
open OneY.PairPTO.Score (Full updated branch)
theorem raised_back {D : Score} {n a b c d k : ℕ} (v : Score.Valid D n)
    (ab : a ≤ b) (hn : b < n)
    (e : updated D c d k i a a ≤ updated D c d k i a b) :
    D a a ≤ D a b := by
  unfold updated at e
  have := v.bound_le ab hn
  split at e <;> split at e <;> grind

theorem strip {E : Scores} {n d : ℕ} {f : ℕ → ℕ} {a b : ℕ}
    (p : Scores.Prepare r n E d (stage r m t).D f)
    (v : Scores.Valid E r n) (hi : i < r) (l : a ≤ b) (h : b < n)
    (e : (stage r m t).D i (f a) (f a) ≤ (stage r m t).D i (f a) (f b)) :
    E i a a ≤ E i a b := by
  generalize he : (stage r m t).D = F at p e
  clear he
  induction p with
  | refl => exact e
  | step p g _ _ _ ih =>
    simp only [Scores.copy,Function.comp_apply] at e
    rw [Score.copy_old g le_rfl,Score.copy_old g (p.mono l)] at e
    exact ih (raised_back ((p.valid v).layer hi) (p.mono l) (p.slot h) e)

theorem aligned (h : Line i x x y) (hx : x.Alive t) (hy : y.Alive t) :
    (stage r m t).D i (x.atCol t) (x.atCol t) ≤
      (stage r m t).D i (x.atCol t) (y.atCol t) := by
  obtain ⟨d,a⟩ := h
  obtain ⟨hi,_,u,v,e⟩ := a.later (le_max_left d t)
  obtain ⟨f,p,q⟩ := prepare (r:=r) (m:=m) (le_max_right d t)
  have l := (pos_lt hx hy).mp ((pos_lt u v).mpr e.lt)
  apply strip p (stage r m t).valid.valid hi l.le (born_le y hy)
  simpa only [Dot.atCol,q _ hx,q _ hy] using e.grade

theorem full_of_score (hi : i < r) (hx : x.Alive t) (hy : y.Alive t) (l : x < y)
    (e : (stage r m t).D i (x.atCol t) (x.atCol t) ≤
      (stage r m t).D i (x.atCol t) (y.atCol t)) : Line i x x y := by
  have u := (pos_lt hx hy).mp l
  exact ⟨t,hi,hx,hx,hy,⟨.refl (born_le _ hx),u,born_le _ hy,e⟩⟩

theorem Event.reflectLine (h : Event t i c u) (hx : x.Alive t) (hy : y.Alive t)
    (px : x < u) (py : y < u) (e : Line j (h.map x) (h.map x) (h.map y)) :
    Line j x x y := by
  have d := aligned e (h.live hx px) (h.live hy py)
  rw [h.col hx px,h.col hy py,h.table] at d
  have q := (pos_lt hy (show u.Alive t from h.ok.1.2.1)).mp py
  have z := (pos_lt hx (show u.Alive t from h.ok.1.2.1)).mp px
  simp only [Batch.fire,Scores.copy,Dot.atCol,req] at d
  unfold Dot.atCol at q z
  rw [Score.copy_internal q,Score.copy_internal z] at d
  exact full_of_score e.shape.1 hx hy (lt_of_not_ge (fun l =>
    (l.eq_or_lt.elim (fun k => e.shape.2.2.ne (congrArg h.map k.symm))
      (fun k => (h.strict hy hx py px k).not_ge e.shape.2.2.le)))) d

end OneY.PairPTO.Ribbon
