import OneYTruth.BareGap.FairBound

/-! Taking the union of the anchored and numerical edges over the schedule. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

def Dot.atCol (t : ℕ) (x : Dot r m) := (stage r m t).pos x.name

def Linked (t i : ℕ) (a x y : Dot r m) : Prop :=
  i < r ∧ a.Alive t ∧ x.Alive t ∧ y.Alive t ∧
  Pay (stage r m t).D (stage r m t).width i (a.atCol t) (x.atCol t) (y.atCol t)

def Line (i : ℕ) (a x y : Dot r m) := ∃ t, Linked t i a x y

def Fixed (t i j : ℕ) (x y : Dot r m) : Prop :=
  i < r ∧ x.Alive t ∧ y.Alive t ∧ x < y ∧
  j+2 ≤ (stage r m t).D i (x.atCol t) (y.atCol t)

def Bar (i j : ℕ) (x y : Dot r m) := ∃ t, Fixed t i j x y

theorem Linked.later (e : Linked t i a x y) (p : t ≤ l) : Linked l i a x y := by
  obtain ⟨hi,ha,hx,hy,d⟩ := e
  obtain ⟨f,u,h⟩ := prepare (r:=r) (m:=m) p
  refine ⟨hi,ha.mono p,hx.mono p,hy.mono p,?_⟩
  unfold Dot.atCol
  rw [h _ ha,h _ hx,h _ hy]
  exact d.move (stage r m t).valid.valid hi u

theorem Fixed.later (e : Fixed t i j x y) (p : t ≤ l) : Fixed l i j x y := by
  obtain ⟨hi,hx,hy,hxy,d⟩ := e
  obtain ⟨f,u,h⟩ := prepare (r:=r) (m:=m) p
  refine ⟨hi,hx.mono p,hy.mono p,hxy,?_⟩
  unfold Dot.atCol
  rw [h _ hx,h _ hy]
  exact d.trans (u.ge ((pos_lt hx hy).mp hxy).le)

theorem Line.shape (e : Line i a x y) : i < r ∧ a ≤ x ∧ x < y := by
  obtain ⟨t,h,g,b,c,d⟩ := e
  exact ⟨h,(pos_le g b).mpr d.start.le,(pos_lt b c).mpr d.lt⟩

theorem Line.last (e : Line i a x y) : Line i a a y := by
  obtain ⟨t,h,g,b,c,d⟩ := e
  exact ⟨t,h,g,g,c,.self (d.last (stage r m t).valid.valid h) (d.start.le.trans_lt d.lt)⟩

theorem Line.lower (e : Line i a x y) (l : j < i) : Line j x x y := by
  obtain ⟨t,h,_,b,c,d⟩ := e
  exact ⟨t,l.trans h,b,b,c,d.lower (stage r m t).valid.valid h l⟩

theorem Line.trans (e : Line i a x y) (g : Line i a y z) : Line i a x z := by
  obtain ⟨t,h⟩ := e
  obtain ⟨l,u⟩ := g
  obtain ⟨p,q,b,_,d⟩ := h.later (le_max_left t l)
  obtain ⟨_,_,_,c,w⟩ := u.later (le_max_right t l)
  exact ⟨_,p,q,b,c,d.extend (stage r m _).valid.valid p w⟩

theorem Line.before (e : Line i a x z) (g : Line i b y z) (l : a ≤ b) (k : x < y) :
    Line i a x y := by
  obtain ⟨t,h⟩ := e
  obtain ⟨u,f⟩ := g
  obtain ⟨p,q,b,_,d⟩ := h.later (le_max_left t u)
  obtain ⟨_,v,c,_,w⟩ := f.later (le_max_right t u)
  exact ⟨_,p,q,b,c,d.before (stage r m _).valid.valid p w ((pos_le q v).mp l) ((pos_lt b c).mp k)⟩

theorem Bar.lower (e : Bar i t x y) (l : j < i) : Line j x x y := by
  obtain ⟨u,h,hx,hy,z,p⟩ := e
  have m := (pos_lt hx hy).mp z
  exact ⟨u,l.trans h,hx,hx,hy,.self ((stage r _ u).valid.valid.lower_le l h m.le
    (born_le y hy) (lt_of_lt_of_le (Nat.succ_pos _) p)) m⟩

theorem Bar.trans (e : Bar i j x y) (g : Bar i j y z) : Bar i j x z := by
  obtain ⟨t,h⟩ := e
  obtain ⟨l,u⟩ := g
  obtain ⟨p,b,c,d,f⟩ := h.later (le_max_left t l)
  obtain ⟨_,_,a,g,w⟩ := u.later (le_max_right t l)
  exact ⟨_,p,b,a,d.trans g,(((stage r m _).valid.valid.layer p).row_iff
    ((pos_lt b c).mp d).le ((pos_lt c a).mp g).le (born_le z a) w).mp f⟩

theorem Bar.lt (e : Bar i j x y) : x < y := by obtain ⟨_,_,_,_,h,_⟩ := e; exact h

theorem Bar.less (e : Bar i j x y) {k} (p : k ≤ j) : Bar i k x y := by
  obtain ⟨t,l,h,c,d,z⟩ := e
  exact ⟨t,l,h,c,d,le_trans (by omega) z⟩

end OneY.PairPTO.Ribbon
