import OneYTruth.BareGap.Reachable

/-! Full and anchored payments on a finite table. The key of an anchored payment is a physical column. -/
namespace OneY.PairPTO.Ribbon
open Score (Root Full)
open Price (old old_of_lt old_of_ge old_lt old_cut old_strict)
variable {D E : Scores} {d n m i j k l x y z a b r c u : ℕ} {f : ℕ → ℕ}

structure Pay (D : Scores) (n i a x y : ℕ) : Prop where
  start : Full (D i) n a x
  lt : x < y
  bound : y < n
  grade : D i a a ≤ D i x y

variable {s : ℕ}

theorem Pay.last (p : Pay D n i a x y) (v : Scores.Valid D s n) (li : i < s) :
    Full (D i) n a y :=
  (Root.along (v.layer li) ⟨p.start,rfl⟩ p.lt.le p.bound p.grade).1

theorem Pay.pos (p : Pay D n i a x y) (v : Scores.Valid D s n) (li : i < s) :
    0 < D i x y :=
  ((v.layer li).diag (p.start.le.trans_lt p.start.valid)).trans_le p.grade

theorem Pay.lower (p : Pay D n i a x y) (v : Scores.Valid D s n) (li : i < s)
    (e : j < i) : Pay D n j x x y :=
  ⟨.refl p.start.valid,p.lt,p.bound,(v.lower e li p.lt p.bound (p.pos v li)).ge⟩

theorem Pay.move (p : Pay D n i a x y) (v : Scores.Valid D s n) (li : i < s)
    (t : Scores.Prepare s n D m E f) : Pay E m i (f a) (f x) (f y) :=
  ⟨t.full p.start,t.strict p.lt,t.slot p.bound,t.read v li p.lt.le p.start p.grade⟩

theorem Pay.self (e : Full (D i) n x y) (p : x < y) : Pay D n i x x y :=
  ⟨.refl (p.trans e.valid),p,e.valid,e.score.ge⟩

theorem Pay.extend (p : Pay D n i a x y) (v : Scores.Valid D s n) (li : i < s)
    (q : Pay D n i a y z) : Pay D n i a x z :=
  ⟨p.start,p.lt.trans q.lt,q.bound,
    ((v.layer li).row_iff p.lt.le q.lt.le q.bound q.grade).mp p.grade⟩

theorem Pay.before (p : Pay D n i a x z) (v : Scores.Valid D s n) (li : i < s)
    (q : Pay D n i b y z) (le : a ≤ b) (lt : x < y) : Pay D n i a x y := by
  have g : D i a a ≤ D i b b := by
    rcases le.eq_or_lt with rfl|ab
    · exact le_rfl
    have := (v.layer li).strict_rows (p.last v li) (q.last v li) ab
    unfold Score.row at this
    omega
  exact ⟨p.start,lt,q.start.valid,
    ((v.layer li).row_iff lt.le q.lt.le q.bound (g.trans q.grade)).mpr p.grade⟩

theorem Pay.weaken (p : Pay D n i a x y) (v : Scores.Valid D s n) (li : i < s)
    (t : Full (D i) n b x) (l : b ≤ a) : Pay D n i b x y := by
  rcases l.eq_or_lt with rfl|u
  · exact p
  have := (v.layer li).strict_rows t p.start u
  unfold Score.row at this
  exact ⟨t,p.lt,p.bound,le_trans (by omega : D i b b ≤ D i a a) p.grade⟩

theorem Pay.inner (p : Pay D n i a x y) (hy : y < u) :
    Pay (Scores.copy D c u k j) (n+(u-c)) i a x y := by
  have ax := p.start.le
  have xy := p.lt
  have yy := p.bound
  refine ⟨⟨ax,by omega,?_⟩,xy,by omega,?_⟩
  · rw [Scores.copy,Score.copy_internal (xy.trans hy),
      Score.copy_internal (ax.trans_lt (xy.trans hy)),p.start.score]
  rw [Scores.copy,Score.copy_internal (ax.trans_lt (xy.trans hy)),Score.copy_internal hy]
  exact p.grade

end OneY.PairPTO.Ribbon
