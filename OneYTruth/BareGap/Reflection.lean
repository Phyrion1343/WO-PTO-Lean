import OneYTruth.BareGap.Reachable

/-! # Mixed positive diagrams (sections 2.2–2.4)
The argument r of an edge is one-based. In the last band only r is
significant. In earlier bands only the physical anchor is significant.
A single response moves the entire prefix, in every band at once.
All uses of the interface have a fixed finite initial width. -/
namespace OneY.PairPTO.Mixed
open Scores
open Score (Root Full)
variable {X : Type} [LinearOrder X] {s m n i j r x y z a b k c u : ℕ}
  {f g : ℕ → X} {D : Scores}

def Ordered (f : ℕ → X) (n : ℕ) := ∀ ⦃x y⦄, x < y → y < n → f x < f y

def Cheaper (s i : ℕ) (a : X) (r k : ℕ) (b : X) (p : ℕ) :=
  i < k ∨ i = k ∧ (i+1 = s ∧ r < p ∨ i+1 < s ∧ a < b)

def Allowed (s m i r : ℕ) := i < s ∧ 0 < r ∧ (i+1 = s → r ≤ m)

structure Table (X : Type) [LinearOrder X] (s m : ℕ) where
  rel : ℕ → X → ℕ → X → X → Prop
  weaken : ∀ {i a b r t x y}, Allowed s m i r →
    (i+1 = s → r ≤ t) → (i+1 < s → a ≤ b) → rel i b t x y → rel i a r x y
  trans : ∀ {i a r x y z}, rel i a r x y → rel i a r y z → rel i a r x z
  reflect : ∀ {k b p x v}, rel k b p x v →
    ∀ (u : ℕ) (f : ℕ → X), Ordered f u → (∀ j, j < u → f j < v) →
    ∃ g : ℕ → X, Ordered g u ∧ (∀ j, j < u → g j < x) ∧
      (∀ j, j < u → f j < x → g j = f j) ∧
      (∀ ⦃i r a l h⦄, Allowed s m i r → a ≤ l → l < h → h < u →
        rel i (f a) r (f l) (f h) → rel i (g a) r (g l) (g h)) ∧
      (∀ ⦃i r a l⦄, Allowed s m i r → a ≤ l → l < u → Cheaper s i (f a) r k b p →
        rel i (f a) r (f l) v → rel i (g a) r (g l) x)

variable {W : Table X s m}

structure Label (W : Table X s m) (n : ℕ) (D : Scores) (f : ℕ → X) : Prop where
  ready : Ready s m n D
  ordered : Ordered f n
  edge : ∀ ⦃i x y r a⦄, i < s → x < y → y < n → 0 < r → r ≤ D i x y →
    Root (D i) n x r a → W.rel i (f a) r (f x) (f y)

theorem Ordered.le (q : Ordered f n) (l : x ≤ y) (p : y < n) : f x ≤ f y := by
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (q lt p).le

theorem Ready.allowedRow (d : Scores.Ready s m n D) (hi : i < s)
    (l : x ≤ y) (my : y < n) (hr : 0 < r) (e : r ≤ D i x y) : Allowed s m i r :=
  ⟨hi,hr,fun t => (e.trans ((d.valid.layer hi).bound_le l my)).trans
    (d.static i t _ (l.trans_lt my))⟩

/-- It suffices to preserve the highest key. All other keys of the
sender occur weakly earlier. -/
theorem of_top (d : Scores.Ready s m n D) (o : Ordered f n)
    (h : ∀ ⦃i x y a⦄, i < s → x < y → y < n → 0 < D i x y →
      Root (D i) n x (D i x y) a → W.rel i (f a) (D i x y) (f x) (f y)) :
    Label W n D f := by
  refine ⟨d,o,?_⟩
  intro i x y r a hi xy my hr e t
  obtain ⟨b,⟨v,_⟩,_⟩ := d.shared hi xy.le my (hr.trans_le e) le_rfl
  have ab := t.1.col_le (d.valid.layer hi) v.1 (by rw [t.2,v.2]; exact e)
  exact W.weaken (Ready.allowedRow d hi xy.le my hr e) (fun _ => e)
    (fun _ => o.le ab (v.1.le.trans_lt v.1.valid)) (h hi xy my (hr.trans_le e) v)

structure Reply (W : Table X s m) (n : ℕ) (D : Scores) (c u k j : ℕ)
    (f g : ℕ → X) : Prop where
  ordered : Ordered g u
  below : ∀ ⦃x⦄, x < u → g x < f c
  fixed : ∀ ⦃x⦄, x < c → g x = f x
  internal : ∀ ⦃i r a x y⦄, i < s → x < y → y < u → 0 < r → r ≤ D i x y →
    Root (D i) n x r a → W.rel i (g a) r (g x) (g y)
  template : ∀ ⦃i r a x⦄, i < s → x < u → 0 < r → r ≤ D i x u →
    Root (D i) n x r a → (i < k ∨ i = k ∧ r ≤ j) → W.rel i (g a) r (g x) (f c)

theorem Label.respond (q : Label W n D f) (cu : c < u) (hu : u < n)
    (hk : k < s) (pay : j+1 ≤ D k c u) : ∃ g, Reply W n D c u k j f g := by
  obtain ⟨b,⟨t,p⟩,_⟩ := q.ready.shared hk cu.le hu (Nat.succ_pos j) pay
  have ctrl := q.edge hk cu hu (Nat.succ_pos j) pay t
  obtain ⟨g,o,l,h,inside,atEnd⟩ := W.reflect ctrl u f
    (fun _ _ a b => q.ordered a (b.trans hu)) (fun _ a => q.ordered a hu)
  refine ⟨g,o,fun _ v => l _ v,fun _ v => h _ (v.trans cu) (q.ordered v (cu.trans hu)),?_,?_⟩
  · intro i r a x y hi xy my hr e v
    exact inside (Ready.allowedRow q.ready hi xy.le (my.trans hu) hr e) v.1.le xy my
      (q.edge hi xy (my.trans hu) hr e v)
  intro i r a x hi xu hr e v cheap
  refine atEnd (Ready.allowedRow q.ready hi xu.le hu hr e) v.1.le xu ?_
    (q.edge hi xu hu hr e v)
  rcases cheap with z|⟨rfl,lt⟩
  · exact .inl z
  refine .inr ⟨rfl,?_⟩
  by_cases st : i+1 = s
  · exact .inl ⟨st,by omega⟩
  have d := v.along (q.ready.valid.layer hi) xu.le hu e
  have ab := d.1.col_lt (q.ready.valid.layer hi) p.1 (by rw [d.2,p.2]; omega)
  exact .inr ⟨by omega,q.ordered ab (t.1.le.trans_lt t.1.valid)⟩

def splice (c u : ℕ) (f g : ℕ → X) (x : ℕ) := if x < u then g x else f (x-(u-c))

omit [LinearOrder X] in
theorem splice_left (h : x < u) : splice c u f g x = g x := if_pos h

theorem Reply.old (q : Reply W n D c u k j f g) (cu : c < u) (x : ℕ) :
    splice c u f g (Price.old c u x) = f x := by
  by_cases l : x < c
  · rw [Price.old_of_lt l,splice_left (l.trans cu),q.fixed l]
  rw [Price.old_of_ge (by omega : c ≤ x)]
  simp only [splice,if_neg (show ¬x+(u-c)<u by omega),Nat.add_sub_cancel]

theorem Reply.splice_order (q : Reply W n D c u k j f g) (cu : c < u)
    (o : Ordered f n) : Ordered (splice c u f g) (n+(u-c)) := by
  intro x y xy my
  by_cases l : y < u
  · rw [splice_left l,splice_left (xy.trans l)]
    exact q.ordered xy l
  have ey : y = Price.old c u (y-(u-c)) := by rw [Price.old_of_ge (by omega)]; omega
  rw [ey,q.old cu]
  by_cases p : x < u
  · rw [splice_left p]
    exact (q.below p).trans_le (o.le (by omega) (by omega))
  have ex : x = Price.old c u (x-(u-c)) := by rw [Price.old_of_ge (by omega)]; omega
  rw [ex,q.old cu]
  exact o (by omega) (by omega)

end OneY.PairPTO.Mixed
