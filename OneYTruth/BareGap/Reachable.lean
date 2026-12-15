import OneYTruth.BareGap.Roots

/-! # Root invariants for an arbitrary run
The top band remains bounded by the original width. At *every* lower
band every positive row of a column has a unique physical key. Old
highest keys are exactly transported under arbitrary preparations. -/
namespace OneY.PairPTO.Scores
open Score (Root Full)
variable {D E : Scores} {s n m i j k l x y z a r c u : ℕ} {f : ℕ → ℕ}

def Keyed (D : Scores) (s n : ℕ) := ∀ i, i < s → Score.Complete (D i) n

structure Ready (s m n : ℕ) (D : Scores) : Prop where
  valid : Valid D s n
  roots : Keyed D s n
  static : ∀ i, i+1 = s → ∀ x, x < n → D i x x ≤ m

theorem ready_initial (s m : ℕ) : Ready s m m initial := by
  refine ⟨initial_valid _ _,?_,fun _ _ x h => h⟩
  intro i hi y r my hr b
  unfold initial at *
  exact ⟨r-1,⟨by omega,my,rfl⟩,by change r-1+1 = r; omega⟩

theorem Ready.copy (h : Ready s m n D) (p : c < u) (q : u < n) (hk : k < s)
    (e : j+1 ≤ D k c u) : Ready s m (n+(u-c)) (Scores.copy D c u k j) := by
  refine ⟨h.valid.copy p q hk e,?_,?_⟩
  · intro i hi
    exact (h.roots i hi).copy_rows (h.valid.layer hi) p q (h.valid.allowed p q hk e i)
  intro i hi x hx
  unfold Scores.copy
  by_cases l : x < u
  · rw [Score.copy_internal l]
    exact h.static i hi x (l.trans q)
  have eq : x = Price.old c u (x-(u-c)) := by rw [Price.old_of_ge (by omega)]; omega
  rw [eq,Score.copy_old p (Nat.le_refl _),Score.updated_above (by omega)]
  exact h.static i hi _ (by omega)

theorem Ready.prepare (h : Ready s m n D) (p : Prepare s n D l E f) : Ready s m l E := by
  induction p with
  | refl => exact h
  | step _ a b d t ih => exact ih.copy a b d t

theorem Ready.truncate (h : Ready s m n D) (p : l ≤ n) : Ready s m l D := by
  refine ⟨⟨?_,?_⟩,?_,fun i e x b => h.static i e x (b.trans_le p)⟩
  · intro i e
    have d := h.valid.layer e
    exact ⟨fun b => d.diag (b.trans_le p),fun u b => d.bound u (b.trans_le p),
      fun u b => d.strict u (b.trans_le p),fun u v b => d.same u v (b.trans_le p)⟩
  · exact fun e u v b => h.valid.lower e u v (b.trans_le p)
  intro i e y r b u v
  obtain ⟨a,f,t⟩ := h.roots i e (b.trans_le p) u v
  exact ⟨a,⟨f.le,b,f.score⟩,t⟩

theorem Ready.round (h : Ready s m n D) (p : Round s n D l E) : Ready s m l E := by
  obtain ⟨_,_,_,pre,d,rfl⟩ := p
  exact (h.prepare pre).truncate d.le

theorem Ready.unique (h : Ready s m n D) (hi : i < s) (b : y < n)
    (p : 0 < r) (q : r ≤ D i y y) : ∃! a, Root (D i) n y r a := by
  obtain ⟨a,w⟩ := h.roots i hi b p q
  exact ⟨_,w,fun _ t => t.unique (h.valid.layer hi) w⟩

theorem Ready.shared (h : Ready s m n D) (hi : i < s) (p : x ≤ y) (q : y < n)
    (b : 0 < r) (e : r ≤ D i x y) :
    ∃! a, Root (D i) n x r a ∧ Root (D i) n y r a := by
  have d := h.valid.layer hi
  obtain ⟨a,t,u⟩ := h.unique hi (p.trans_lt q) b (e.trans (d.bound_le p q))
  exact ⟨a,⟨t,t.along d p q e⟩,fun _ w => u _ w.1⟩

theorem Prepare.top_key (p : Prepare s n D l E f) (v : Valid D s n) (hi : i < s)
    (xy : x ≤ y) (t : Root (D i) n x (D i x y) a) :
    Root (E i) l (f x) (E i (f x) (f y)) (f a) := by
  induction p with
  | refl => exact t
  | step p hcu _ _ _ ih =>
    exact ih.old_top ((p.valid v).layer hi) (p.mono xy) hcu

theorem Prepare.static_row (p : Prepare s n D l E f) (hi : i+1 = s) (xy : x ≤ y) :
    E i (f x) (f y) = D i x y := by
  induction p with
  | refl => rfl
  | @step _ _ _ _ _ k _ p hcu _ hk _ ih =>
    simp only [Function.comp_apply,Scores.copy,Score.copy_old hcu (p.mono xy),
      Score.updated_above (show k ≤ i by omega),ih]

/-- A payment-row template strictly below the payment refers to a
column in the frozen segment. -/
theorem Ready.freeze (h : Ready s m n D) (hk : k < s) (cu : c < u) (hu : u < n)
    (pay : j+1 ≤ D k c u) (p : x < u) (e : r ≤ D k x u) (lt : r ≤ j)
    (t : Root (D k) n x r a) : a < c := by
  have d := h.valid.layer hk
  obtain ⟨b,⟨v,w⟩,_⟩ := h.shared hk cu.le hu (Nat.succ_pos j) pay
  have g := t.along d p.le hu e
  have l : D k a a < D k b b := by rw [g.2,w.2]; omega
  exact (g.1.col_lt d w.1 l).trans_le v.1.le

/-- On a lower band a template at or above the cut's old height
uses a column in the copied segment. Below it the key is frozen. -/
theorem Ready.split (h : Ready s m n D) (hi : i < k) (hk : k < s) (cu : c < u)
    (hu : u < n) (pay : j+1 ≤ D k c u) (p : x < u) (e : r ≤ D i x u)
    (t : Root (D i) n x r a) : a < c ↔ r < D i c c := by
  have d := h.valid.layer (hi.trans hk)
  have g := t.along d p.le hu e
  have f : Full (D i) n c u := ⟨cu.le,hu,h.valid.lower hi hk cu hu (by omega)⟩
  constructor
  · intro l
    have := d.strict_rows g.1 f l
    unfold Score.row at this
    have := g.2
    omega
  intro l
  exact g.1.col_lt d f (g.2.trans_lt l)

#print axioms Ready.round
#print axioms Prepare.top_key
#print axioms Ready.freeze
#print axioms Ready.split
end OneY.PairPTO.Scores
