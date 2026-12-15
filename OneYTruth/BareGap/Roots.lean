import OneYTruth.PairPTO.Rank

/-! # Physical keys of the finite score tables (section 2.3)
Rows are one-based here, as in Score. The value zero is absence.
The root is a column, not a row number. -/
namespace OneY.PairPTO.Score
open Price (old old_of_ge old_of_lt old_lt old_strict)
variable {D : Score} {n i k j u c x y z a b r : Nat}

def Root (D : Score) (n y r x : Nat) := Full D n x y ∧ D x x = r
def Complete (D : Score) (n : Nat) :=
  ∀ ⦃y r⦄, y < n → 0 < r → r ≤ D y y → ∃ x, Root D n y r x

theorem Full.col_lt (h : Valid D n) (f : Full D n x z) (g : Full D n y z)
    (l : D x x < D y y) : x < y := by
  rcases Nat.lt_trichotomy x y with e|e|e
  · exact e
  · subst y; omega
  have := h.strict_rows g f e
  unfold row at this
  omega

theorem Full.col_le (h : Valid D n) (f : Full D n x z) (g : Full D n y z)
    (l : D x x ≤ D y y) : x ≤ y := by
  by_contra! e
  have := h.strict_rows g f e
  unfold row at this
  omega

theorem Root.unique (h : Valid D n) (f : Root D n z r x) (g : Root D n z r y) : x = y :=
  Nat.le_antisymm (f.1.col_le h g.1 (f.2.trans g.2.symm).le)
    (g.1.col_le h f.1 (g.2.trans f.2.symm).le)

theorem Root.along (h : Valid D n) (f : Root D n x r a) (l : x ≤ y) (m : y < n)
    (e : r ≤ D x y) : Root D n y r a := by
  have t := h.same_le f.1.le l m
  have b := h.bound_le (f.1.le.trans l) m
  have p := f.1.score
  have q := f.2
  exact ⟨⟨f.1.le.trans l,m,by omega⟩,q⟩

theorem Root.common (h : Valid D n) (f : Root D n x r a) (g : Root D n y r b)
    (l : x ≤ y) (e : r ≤ D x y) : a = b :=
  (f.along h l g.1.valid e).unique h g

theorem Valid.row_iff (h : Valid D n) (l : x ≤ y) (p : y ≤ z) (m : z < n)
    (t : r ≤ D y z) : r ≤ D x y ↔ r ≤ D x z := by
  have := h.same_le l p m
  omega

theorem Full.top_preserved (h : Valid D n) (f : Full D n a x)
    (q : D a a = D x y) :
    updated D c u k i a a = updated D c u k i x y := by
  unfold updated
  by_cases p : D c c ≤ D a a
  · have b := h.branch_iff (c := c) (k := k) (i := i) f.le f.valid (f.score.symm ▸ p)
    simp only [b,q]
  rw [← q]
  simp only [p,and_false,if_false]

theorem Root.internal (f : Root D n y r a) (p : y < u) (q : u < n) :
    Root (copy D c u k j i) (n+(u-c)) y r a := by
  have l := Nat.lt_of_le_of_lt f.1.le p
  refine ⟨⟨f.1.le,by omega,?_⟩,?_⟩
  · rw [copy_internal p,copy_internal l,f.1.score]
  rw [copy_internal l,f.2]

theorem Root.old_top (h : Valid D n) (f : Root D n x (D x y) a)
    (l : x ≤ y) (p : c < u) :
    Root (copy D c u k j i) (n+(u-c)) (old c u x)
      (copy D c u k j i (old c u x) (old c u y)) (old c u a) := by
  refine ⟨f.1.copy_old p,?_⟩
  rw [copy_old p (Nat.le_refl _),copy_old p l]
  exact f.1.top_preserved h f.2

/-- All old rows strictly outside the raised part keep their old
numeric label. This includes the low rows inside a raised column. -/
theorem Root.unchanged (h : Valid D n) (f : Root D n y r a) (p : c < u)
    (q : ¬branch D c k i y ∨ r < D c c) :
    Root (copy D c u k j i) (n+(u-c)) (old c u y) r (old c u a) := by
  refine ⟨f.1.copy_old p,?_⟩
  rw [copy_old p (Nat.le_refl _)]
  unfold updated
  rw [if_neg, f.2]
  rintro ⟨b,e⟩
  have d := (h.branch_iff f.1.le f.1.valid (f.1.score.symm ▸ e)).mp b
  exact q.elim (fun n => n d) (fun t => (Nat.not_lt_of_le (e.trans f.2.le)) t)

/-- Above the new interval the label shifts by exactly Δ. -/
theorem Root.raised (h : Valid D n) (f : Root D n y r a) (p : c < u)
    (b : branch D c k i y) (l : D c c ≤ r) :
    Root (copy D c u k j i) (n+(u-c)) (old c u y) (r+(D u u-D c c)) (old c u a) := by
  refine ⟨f.1.copy_old p,?_⟩
  have q := l.trans f.2.ge
  have d := (h.branch_iff f.1.le f.1.valid (f.1.score.symm ▸ q)).mpr b
  rw [copy_old p (Nat.le_refl _),updated,if_pos ⟨d,q⟩,f.2]

theorem Valid.full_branch (h : Valid D n) (b : branch D c k i y) (m : y < n) :
    Full D n c y := ⟨b.2.1,m,Nat.le_antisymm (h.bound_le b.2.1 m) b.2.2⟩

/-- A root in the added interval comes from the copy of [c,u).
The root of the old endpoint u itself is excluded. -/
theorem Root.inserted (h : Valid D n) (p : c < u) (m : u < n)
    (ok : Allowed D c u k j i) (b : branch D c k i y) (my : y < n)
    (f : Root D n u r a) (l : D c c ≤ r) (t : r < D u u) :
    c ≤ a ∧ a < u ∧ Root (copy D c u k j i) (n+(u-c)) (old c u y) r a := by
  have e : Full D n c u := ⟨p.le,m,ok.1 b.1⟩
  have ca := e.col_le h f.1 (l.trans f.2.ge)
  have au := f.1.col_lt h (.refl m) (f.2.trans_lt t)
  refine ⟨ca,au,h.copy_full_below p m ca au b.1 e.score f.1.score (h.full_branch b my),?_⟩
  rw [copy_internal au,f.2]

theorem Complete.copy_old_column (h : Valid D n) (d : Complete D n) (p : c < u)
    (m : u < n) (ok : Allowed D c u k j i) (my : y < n) (hr : 0 < r)
    (le : r ≤ copy D c u k j i (old c u y) (old c u y)) :
    ∃ a, Root (copy D c u k j i) (n+(u-c)) (old c u y) r a := by
  rw [copy_old p (Nat.le_refl _)] at le
  by_cases b : branch D c k i y
  · have cy := h.full_branch b my
    have cy' : D c c ≤ D y y := by
      rcases Nat.eq_or_lt_of_le cy.le with rfl|lt
      · exact le_rfl
      exact (cy.score.symm.trans_lt (h.strict lt my)).le
    rw [updated,if_pos ⟨b,cy'⟩] at le
    by_cases lo : r < D c c
    · obtain ⟨a,f⟩ := d my hr (by omega)
      exact ⟨_,f.unchanged h p (.inr lo)⟩
    by_cases mid : r < D u u
    · obtain ⟨a,f⟩ := d m hr mid.le
      exact ⟨_,(f.inserted h p m ok b my (by omega) mid).2.2⟩
    have := h.diag (p.trans m)
    have := h.strict p m
    have := ok.1 b.1
    obtain ⟨a,f⟩ := d (r := r-(D u u-D c c)) my (by omega) (by omega)
    have t := f.raised (j := j) h p b (by omega)
    rw [show r-(D u u-D c c)+(D u u-D c c) = r by omega] at t
    exact ⟨_,t⟩
  rw [updated,if_neg (fun t => b t.1)] at le
  obtain ⟨a,f⟩ := d my hr le
  exact ⟨_,f.unchanged h p (.inl b)⟩

theorem Complete.copy_rows (h : Valid D n) (d : Complete D n) (p : c < u)
    (m : u < n) (ok : Allowed D c u k j i) :
    Complete (copy D c u k j i) (n+(u-c)) := by
  intro y r my hr le
  by_cases l : y < u
  · rw [copy_internal l] at le
    obtain ⟨a,f⟩ := d (l.trans m) hr le
    exact ⟨_,f.internal l m⟩
  have e : y = old c u (y-(u-c)) := by rw [old_of_ge (by omega)]; omega
  rw [e] at le ⊢
  exact d.copy_old_column h p m ok (by omega) hr le

end OneY.PairPTO.Score
