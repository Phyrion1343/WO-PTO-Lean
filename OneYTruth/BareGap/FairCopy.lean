import OneYTruth.BareGap.FairSlice

/-! Reading all columns and edges with the same map at a scheduled cut. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

variable {N k : ℕ} {s : Finset (Dot r m)}
namespace Event
variable (h : Event t i c u)
include h in
theorem table : stage r m (t+1) = (stage r m t).fire _ h.ok := stage_fire h.now h.ok

open scoped Classical in
noncomputable def map (h : Event t i c u) (x : Dot r m) : Dot r m :=
  ⟨if (stage r m t).Before x.name u.name then (stage r m t).read (req i c u) x.name
    else x.name, by
      split
      · next b => exact ⟨t+1,by rw [h.table]; exact Batch.read_lt _ _ h.ok b⟩
      exact x.born⟩

theorem name (hx : x.Alive t) (l : x < u) :
    (h.map x).name = (stage r m t).read (req i c u) x.name := by
  classical
  exact if_pos (lt_at hx (show u.Alive t from h.ok.1.2.1) l)

theorem live (hx : x.Alive t) (l : x < u) : (h.map x).Alive (t+1) := by
  unfold Dot.Alive
  rw [h.name hx l,h.table]
  exact Batch.read_lt _ _ h.ok (lt_at hx h.ok.1.2.1 l)

theorem col (hx : x.Alive t) (l : x < u) :
    (h.map x).atCol (t+1) = x.atCol t := by
  unfold Dot.atCol
  rw [h.name hx l,h.table]
  exact Batch.pos_read _ _ h.ok (lt_at hx h.ok.1.2.1 l)

theorem left (hx : x.Alive t) (l : x < u) : h.map x < c := by
  change ∃ t, (stage _ _ t).Before _ _
  refine ⟨t+1,?_⟩
  rw [h.name hx l,h.table]
  exact Batch.read_below _ _ h.ok (lt_at hx h.ok.1.2.1 l)

theorem same (hx : x.Alive t) (l : x < u) (e : x < c) : h.map x = x := by
  apply Dot.ext
  rw [h.name hx l,Batch.read]
  exact if_pos (lt_at hx (show c.Alive t from h.ok.1.1) e).2.2

theorem strict (hx : x.Alive t) (hy : y.Alive t) (l : x < u) (p : y < u) (e : x < y) :
    h.map x < h.map y := by
  apply (pos_lt (h.live hx l) (h.live hy p)).mpr
  change (h.map x).atCol _ < (h.map y).atCol _
  rw [h.col hx l,h.col hy p]
  exact (pos_lt hx hy).mp e

theorem keep (p : Linked t j a x y) (l : y < u) :
    Line j (h.map a) (h.map x) (h.map y) := by
  obtain ⟨q,ha,hx,hy,e⟩ := p
  have b := ((pos_lt hx hy).mpr e.lt).trans l
  have d := lt_of_le_of_lt ((pos_le ha hx).mpr e.start.le) b
  refine ⟨t+1,q,h.live ha d,h.live hx b,h.live hy l,?_⟩
  rw [h.col ha d,h.col hx b,h.col hy l,h.table]
  exact e.inner ((pos_lt hy (show u.Alive t from h.ok.1.2.1)).mp l)

theorem num (p : Fixed t j k x y) (l : y < u) : Bar j k (h.map x) (h.map y) := by
  obtain ⟨q,hx,hy,e,d⟩ := p
  have b := e.trans l
  refine ⟨t+1,q,h.live hx b,h.live hy l,h.strict hx hy b l e,?_⟩
  rw [h.col hx b,h.col hy l,h.table]
  have v := (pos_lt hy (show u.Alive t from h.ok.1.2.1)).mp l
  exact d.trans_eq (Score.copy_internal v).symm

theorem across (p : Linked t j a x u)
    (l : j < i ∨ j = i ∧ (stage r m t).D j (a.atCol t) (a.atCol t) ≤
      (stage r m t).cost (req i c u)) :
    Line j (h.map a) (h.map x) c := by
  obtain ⟨q,ha,hx,hy,e⟩ := p
  have b := (pos_lt hx hy).mpr e.lt
  have d := lt_of_le_of_lt ((pos_le ha hx).mpr e.start.le) b
  have hc : c.Alive t := h.ok.1.1
  refine ⟨t+1,q,h.live ha d,h.live hx b,hc.mono (Nat.le_succ t),?_⟩
  rw [h.col ha d,h.col hx b]
  unfold Dot.atCol
  rw [h.table,Batch.pos_old _ _ h.ok hc]
  exact ((stage r m t).cut _ h.ok).project e l

theorem across_num (p : Fixed t j k x u)
    (l : j < i ∨ j = i ∧ k+2 ≤ (stage r m t).cost (req i c u)) :
    Bar j k (h.map x) c := by
  obtain ⟨q,hx,hy,e,d⟩ := p
  have hc : c.Alive t := h.ok.1.1
  refine ⟨t+1,q,h.live hx e,hc.mono (Nat.le_succ t),h.left hx e,?_⟩
  rw [h.col hx e]
  unfold Dot.atCol
  rw [h.table,Batch.pos_old _ _ h.ok hc]
  exact ((stage r m t).cut _ h.ok).read ((pos_lt hx hy).mp e) d l

end Event

end OneY.PairPTO.Ribbon
