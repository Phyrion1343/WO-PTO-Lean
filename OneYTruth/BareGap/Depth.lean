import OneYTruth.BareGap.Simultaneous

/-! Height witnesses use the first three full links of band zero. They are kept inside the prefix. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

variable {N k : ℕ} {s : Finset (Dot r m)} {f : Dot r m → Dot r m}

def Tall (a : Dot r m) := ∃ t, a.Alive t ∧ 4 ≤ (stage r m t).D 0 (a.atCol t) (a.atCol t)

theorem Tall.move {t l : ℕ} (e : x.Alive t)
    (b : 4 ≤ (stage r m t).D 0 (x.atCol t) (x.atCol t)) (p : t ≤ l) :
    4 ≤ (stage r m l).D 0 (x.atCol l) (x.atCol l) := by
  obtain ⟨f,u,h⟩ := prepare (r:=r) (m:=m) p
  unfold Dot.atCol
  rw [h _ e]
  exact b.trans (u.ge le_rfl)

theorem Tall.bar (h : Tall a) (e : Line 0 a x y) : Bar 0 2 x y := by
  obtain ⟨u,ha,b⟩ := h
  obtain ⟨t,d⟩ := e
  obtain ⟨p,_,hx,hy,g⟩ := d.later (le_max_left t u)
  exact ⟨_,p,hx,hy,(pos_lt hx hy).mpr g.lt,(Tall.move ha b (le_max_right t u)).trans g.grade⟩

theorem Bar.tall (h : Bar 0 2 x y) : Tall x ∧ Tall y := by
  obtain ⟨t,p,b,c,l,d⟩ := h
  have v := (stage r m t).valid.valid.layer p
  have z := (pos_lt b c).mp l
  exact ⟨⟨t,b,d.trans (v.bound z (born_le _ c))⟩,⟨t,c,d.trans (v.strict z (born_le _ c)).le⟩⟩

theorem Line.down (h : Line i a x y) (q : Line i b b x) (l : b ≤ a) :
    Line i b x y := by
  obtain ⟨t,p⟩ := h
  obtain ⟨u,v⟩ := q
  obtain ⟨hi,ha,hx,hy,e⟩ := p.later (le_max_left t u)
  obtain ⟨_,hb,_,_,d⟩ := v.later (le_max_right t u)
  have v := (stage r m (max t u)).valid.valid
  exact ⟨_,hi,hb,hx,hy,e.weaken v hi (d.last v hi) ((pos_le hb ha).mp l)⟩

theorem Line.fromLeft (h : Line i a a y) (q : Line i b x y)
    (l : a ≤ b) (p : a < x) : Line i a a x := h.before q l p

theorem Line.anchor (h : Line i a x y) (l : a < x) : Line i a a x :=
  h.last.before h le_rfl l

theorem Line.up (h : Line i a a x) (g : Line i x x y) :
    Line i a a y := h.trans (g.down h h.shape.2.2.le)

theorem Line.cross (h : Line i a x y) (g : Line i y y z) :
    Line i a x z := h.trans (g.down h.last h.last.shape.2.2.le)

theorem Line.low (h : Line i a x y) (p : Tall a) : Bar 0 2 x y := by
  rcases Nat.eq_zero_or_pos i with e|l
  · subst i; exact p.bar h
  have q : Tall x := by
    rcases h.shape.2.1.eq_or_lt with e|u
    · exact e ▸ p
    exact (p.bar ((h.anchor u).lower l)).tall.2
  exact q.bar (h.lower l)

theorem line_fire (N : ℕ) (b : ∀ x ∈ s, x < u)
    (e : Line i a c u) (high : Tall a) :
    ∃ f, Reindex s N c f ∧
      (∀ l k, k < N → l < i ∨ l = 0 ∧ k < 2 → ∀ x ∈ s, Bar l k x u → Bar l k (f x) c) ∧
      (∀ l, ∀ z ∈ s, l < i ∨ l = i ∧ z < a → ∀ x ∈ s, Line l z x u → Line l (f z) (f x) c) := by
  obtain ⟨l,d⟩ := e
  obtain ⟨v,w⟩ := (show Line i a c u from ⟨l,d⟩).low high
  obtain ⟨o,h⟩ := slice (insert u s) N
  obtain ⟨t,mt,y⟩ := fair (req i c u) (o+v+l)
  have p := w.later (show v ≤ t by omega)
  have g := d.later (show l ≤ t by omega)
  have seen := h.later (show o ≤ t by omega)
  have q : Event t i c u := by
    refine ⟨y,lt_at p.2.1 p.2.2.1 p.2.2.2.1,g.1,?_⟩
    change (if i = 0 then 1 else 0) < (stage _ _ t).D i (c.atCol t) (u.atCol t)
    split
    · next e => rw [e]; exact lt_of_lt_of_le (by decide : 1 < 2+2) p.2.2.2.2
    exact g.2.2.2.2.pos (stage r m t).valid.valid g.1
  refine ⟨q.map,q.reindex seen b,?_,?_⟩
  · intro j k n z x hx f
    apply q.across_num (seen.2.2 x (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self ..)
      _ _ n f)
    rcases z with p|⟨rfl,z⟩
    · exact .inl p
    rcases Nat.eq_zero_or_pos i with h|h
    · subst i
      refine .inr ⟨rfl,?_⟩
      change k+2 ≤ (stage _ _ t).D 0 (c.atCol t) (u.atCol t) - 1
      have := p.2.2.2.2
      omega
    exact .inl h
  intro l z hz p x hx f
  have e := seen.2.1 z (Finset.mem_insert_of_mem hz) x (Finset.mem_insert_of_mem hx) _
    (Finset.mem_insert_self ..) _ f
  apply q.across e
  rcases p with w|⟨rfl,k⟩
  · exact .inl w
  refine .inr ⟨rfl,?_⟩
  have v := (stage r m t).valid.valid
  have h := (v.layer e.1).strict_rows (e.2.2.2.2.last v e.1) (g.2.2.2.2.last v g.1)
    ((pos_lt e.2.1 g.2.1).mp k)
  unfold Score.row at h
  have := g.2.2.2.2.grade
  change _ ≤ (stage _ _ t).D l (c.atCol t) (u.atCol t) - 1
  omega

end OneY.PairPTO.Ribbon
