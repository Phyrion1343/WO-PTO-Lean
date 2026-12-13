import OneY.PairPTO.Score

/-!
# Doubled row scale, geometric comparison §3

Entries are encoded as one plus the highest row, with zero meaning absence.
A physical off-diagonal score may fall *between* ticks of the scale, even
when the corresponding abstract entry is zero. Only diagonals are exact.
The proofs work for every offset B, including zero.
-/

namespace OneY.PairPTO.Scale

def Reads (B d e : Nat) : Prop := ∀ q, q < d ↔ B + 2*q < e

variable {B d e d' e' t : Nat}

theorem reads_iff : Reads B d e ↔
    (d = 0 ∧ e ≤ B) ∨ (0 < d ∧ B + 2*(d-1) < e ∧ e ≤ B+2*d) := by
  constructor
  · intro h
    have := h d
    have := h (d-1)
    omega
  · intro h q
    omega

theorem Reads.zero (B : Nat) : Reads B 0 0 := fun q => by omega

theorem Reads.pay (B j : Nat) : Reads B j (B+2*j) := fun q => by omega

theorem Reads.min (h : Reads B d e) (h' : Reads B d' e') :
    Reads B (min d d') (min e e') := by
  intro q
  rw [Nat.lt_min, Nat.lt_min, h q, h' q]

theorem Reads.lift (h : Reads B d e) (hd : 0 < d) (t : Nat) :
    Reads B (d+t) (e+2*t) := by
  rw [reads_iff] at h ⊢
  omega

theorem Reads.exact (hd : 0 < d) (he : e = B + 2*(d-1) + 1) : Reads B d e := by
  rw [reads_iff]
  omega

theorem Reads.positive (h : Reads B d e) (he : e = B + 2*(d-1) + 1) : 0 < d := by
  have := h 0
  omega

theorem Reads.cut (h : Reads B d e) (hd' : 0 < d') (he' : e' = B + 2*(d'-1) + 1) :
    d' ≤ d ↔ e' ≤ e := by
  have := h (d'-1)
  omega

theorem difference (hd : 0 < d) (hd' : 0 < d') (he : e = B+2*(d-1)+1)
    (he' : e' = B+2*(d'-1)+1) : e'-e = 2*(d'-d) := by omega

/-- A selected subsequence of physical columns reads the abstract table. -/
structure Models (B r n : Nat) (D E : Scores) (f : Nat → Nat) : Prop where
  increasing : ∀ {x y}, x < y → y < n → f x < f y
  diag : ∀ {i x}, i < r → x < n → E i (f x) (f x) = B+2*(D i x x-1)+1
  reads : ∀ {i x y}, i < r → x ≤ y → y < n → Reads B (D i x y) (E i (f x) (f y))

/-- Relative physical positions in the ordinary complete-input copy. -/
def moved (f : Nat → Nat) (c u x : Nat) : Nat :=
  if x < u then f x else Price.old (f c) (f u) (f (x-(u-c)))

variable {r n c u k j i x y : Nat} {D E F : Scores} {f g : Nat → Nat}

theorem moved_input (hx : x < u) : moved f c u x = f x := if_pos hx

theorem moved_old (inc : ∀ {x y}, x < y → y < n → f x < f y)
    (hcu : c < u) (hu : u < n) :
    moved f c u (Price.old c u x) = Price.old (f c) (f u) (f x) := by
  by_cases hxc : x < c
  · rw [Price.old_of_lt hxc,moved_input (Nat.lt_trans hxc hcu),
      Price.old_of_lt (inc hxc (Nat.lt_trans hcu hu))]
  · rw [Price.old_of_ge (by omega : c ≤ x)]
    simp only [moved,if_neg (show ¬(x+(u-c) < u) by omega),Nat.add_sub_cancel]

theorem monotone (inc : ∀ {x y}, x < y → y < n → f x < f y) (hxy : x ≤ y) (hy : y < n) :
    f x ≤ f y := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | l
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (inc l hy)

theorem moved_strict (inc : ∀ {x y}, x < y → y < n → f x < f y)
    (hcu : c < u) (hu : u < n) (hxy : x < y) (hy : y < n+(u-c)) :
    moved f c u x < moved f c u y := by
  by_cases hyu : y < u
  · rw [moved_input hyu,moved_input (Nat.lt_trans hxy hyu)]
    exact inc hxy (Nat.lt_trans hyu hu)
  have hy' : y - (u-c) < n := by omega
  have hcy : c ≤ y - (u-c) := by omega
  conv => rhs; rw [moved,if_neg hyu]
  by_cases hxu : x < u
  · rw [moved_input hxu,Price.old_of_ge (monotone inc hcy hy')]
    have := inc hxu hu
    have := monotone inc hcy hy'
    omega
  · rw [moved,if_neg hxu]
    exact Price.old_strict (inc (by omega) hy')

namespace Models

variable (a : Models B r n D E f)
include a

theorem positive (hi : i < r) (hx : x < n) : 0 < D i x x :=
  (a.reads hi (Nat.le_refl _) hx).positive (a.diag hi hx)

theorem pay (hk : k < r) (hcu : c < u) (hu : u < n) (hpay : j+1 ≤ D k c u) :
    (B+2*j)+1 ≤ E k (f c) (f u) :=
  ((a.reads hk (Nat.le_of_lt hcu) hu) j).mp hpay

theorem cut (hi : i < r) (hc : c < n) (hxy : x ≤ y) (hy : y < n) :
    D i c c ≤ D i x y ↔ E i (f c) (f c) ≤ E i (f x) (f y) :=
  (a.reads hi hxy hy).cut (a.positive hi hc) (a.diag hi hc)

theorem difference (hi : i < r) (hc : c < n) (hu : u < n) :
    E i (f u) (f u) - E i (f c) (f c) = 2*(D i u u-D i c c) :=
  Scale.difference (a.positive hi hc) (a.positive hi hu) (a.diag hi hc) (a.diag hi hu)

theorem branch (hi : i < r) (hcx : c ≤ x) (hx : x < n) :
    Score.branch (D i) c k i x ↔ Score.branch (E i) (f c) k i (f x) := by
  unfold Score.branch
  simp only [hcx, monotone a.increasing hcx hx, true_and,
    a.cut hi (Nat.lt_of_le_of_lt hcx hx) hcx hx]

theorem updated (hi : i < r) (hu : u < n) (hcx : c ≤ x) (hxy : x ≤ y) (hy : y < n) :
    Reads B (Score.updated (D i) c u k i x y)
      (Score.updated (E i) (f c) (f u) k i (f x) (f y)) := by
  have hx := Nat.lt_of_le_of_lt hxy hy
  have hc := Nat.lt_of_le_of_lt hcx hx
  unfold Score.updated
  simp only [← a.branch (k := k) hi hcx hx,← a.cut hi hc hxy hy]
  split
  · next h =>
    rw [a.difference hi hc hu]
    exact (a.reads hi hxy hy).lift (Nat.lt_of_lt_of_le (a.positive hi hc) h.2) _
  · exact a.reads hi hxy hy

theorem updated_diag (hi : i < r) (hu : u < n) (hcx : c ≤ x) (hx : x < n) :
    Score.updated (E i) (f c) (f u) k i (f x) (f x) =
      B+2*(Score.updated (D i) c u k i x x-1)+1 := by
  have hc := Nat.lt_of_le_of_lt hcx hx
  unfold Score.updated
  simp only [← a.branch (k := k) hi hcx hx,← a.cut hi hc (Nat.le_refl _) hx]
  split
  · rw [a.difference hi hc hu,a.diag hi hx]
    have := a.positive hi hx
    omega
  · exact a.diag hi hx

theorem cap (hi : i < r) (hu : u < n) :
    Reads B (Score.cap (D i) u k j i) (Score.cap (E i) (f u) k (B+2*j) i) := by
  unfold Score.cap
  split
  · exact a.reads hi (Nat.le_refl _) hu
  split
  · exact Reads.pay _ _
  · exact Reads.zero _

theorem seam (hi : i < r) (hu : u < n) (hxu : x < u) (hcy : c ≤ y) (hy : y < n) :
    Reads B (Score.seam (D i) c u k j i x y)
      (Score.seam (E i) (f c) (f u) k (B+2*j) i (f x) (f y)) :=
  ((a.cap hi hu).min (a.reads hi (Nat.le_of_lt hxu) hu)).min
    (a.updated hi hu (Nat.le_refl _) hcy hy)

theorem restrict {m : Nat} (hm : m ≤ n) : Models B r m D E f := by
  refine ⟨fun h h' => a.increasing h (Nat.lt_of_lt_of_le h' hm),
    fun i h => a.diag i (Nat.lt_of_lt_of_le h hm),
    fun i h h' => a.reads i h (Nat.lt_of_lt_of_le h' hm)⟩

theorem transport (inc : ∀ {x y}, x < y → y < n → g x < g y)
    (eq : ∀ {i x y}, i < r → x ≤ y → y < n → F i (g x) (g y) = E i (f x) (f y)) :
    Models B r n D F g where
  increasing := inc
  diag := by
    intro i x hi hx
    rw [eq hi (Nat.le_refl _) hx, a.diag hi hx]
  reads := by
    intro i x y hi hxy hy
    rw [eq hi hxy hy]
    exact a.reads hi hxy hy

theorem trim {m : Nat} (hm : m ≤ n)
    (inc : ∀ {x y}, x < y → y < m → g x < g y)
    (eq : ∀ {i x y}, i < r → x ≤ y → y < m → F i (g x) (g y) = E i (f x) (f y)) :
    Models B r m D F g := (a.restrict hm).transport inc eq

end Models

/-- Exact integer identities on the selected columns of a physical
transition. No equation involving an unselected output column is needed.
The parameter j denotes the physical row. -/
structure Transition (r n c u k j : Nat) (E F : Scores) (f g : Nat → Nat) : Prop where
  increasing : ∀ {x y}, x < y → y < n+(u-c) → g x < g y
  input : ∀ {i x y}, i < r → x ≤ y → y < u → F i (g x) (g y) = E i (f x) (f y)
  old : ∀ {i x y}, i < r → x ≤ y → y < n →
    F i (g (Price.old c u x)) (g (Price.old c u y)) =
      Score.updated (E i) (f c) (f u) k i (f x) (f y)
  cross : ∀ {i x y}, i < r → c ≤ x → x < u → c ≤ y → y < n →
    F i (g x) (g (Price.old c u y)) = Score.seam (E i) (f c) (f u) k j i (f x) (f y)

theorem Transition.of_eq
    (inc : ∀ {x y}, x < y → y < n → f x < f y)
    (hcu : c < u) (hu : u < n)
    (inc' : ∀ {x y}, x < y → y < n+(u-c) → g x < g y)
    (eq : ∀ {i x y}, i < r → x ≤ y → y < n+(u-c) →
      F i (g x) (g y) = Scores.copy E (f c) (f u) k j i (moved f c u x) (moved f c u y)) :
    Transition r n c u k j E F f g := by
  refine ⟨inc',?_,?_,?_⟩
  · intro i x y hi hxy hy
    rw [eq hi hxy (by omega),moved_input hy,moved_input (Nat.lt_of_le_of_lt hxy hy)]
    exact Score.copy_internal (inc hy hu)
  · intro i x y hi hxy hy
    have lo : Price.old c u x ≤ Price.old c u y := by
      unfold Price.old
      split <;> split <;> omega
    rw [eq hi lo (Price.old_lt hy),moved_old inc hcu hu,moved_old inc hcu hu]
    exact Score.copy_old (inc hcu hu) (monotone inc hxy hy)
  · intro i x y hi hcx hx hcy hy
    have lo : x ≤ Price.old c u y := by rw [Price.old_of_ge hcy]; omega
    rw [eq hi lo (Price.old_lt hy),moved_input hx,moved_old inc hcu hu]
    exact Score.copy_cross (inc hcu hu) (monotone inc hcx (Nat.lt_trans hx hu))
      (inc hx hu) (monotone inc hcy hy)

theorem Transition.canonical
    (inc : ∀ {x y}, x < y → y < n → f x < f y) (hcu : c < u) (hu : u < n) :
    Transition r n c u k j E (Scores.copy E (f c) (f u) k j) f (moved f c u) :=
  .of_eq inc hcu hu (fun l b => moved_strict inc hcu hu l b) (by intros; rfl)

namespace Models

variable (a : Models B r n D E f)
include a

theorem updated_all (hi : i < r) (hu : u < n) (hcu : c < u) (hxy : x ≤ y) (hy : y < n) :
    Reads B (Score.updated (D i) c u k i x y)
      (Score.updated (E i) (f c) (f u) k i (f x) (f y)) := by
  rcases Nat.lt_or_ge x c with hxc|hcx
  · rw [Score.updated_frozen hxc,Score.updated_frozen (a.increasing hxc (Nat.lt_trans hcu hu))]
    exact a.reads hi hxy hy
  · exact a.updated hi hu hcx hxy hy

/-- Every concrete transition satisfying the three local equations decodes
to the abstract preparation. There are no requirements on unselected columns. -/
theorem simulate (hcu : c < u) (hu : u < n)
    (tr : Transition r n c u k (B+2*j) E F f g) :
    Models B r (n+(u-c)) (Scores.copy D c u k j) F g := by
  have old : ∀ z, u ≤ z → z < n+(u-c) →
      ∃ w, c ≤ w ∧ w < n ∧ z = Price.old c u w := by
    intro z hz hzn
    refine ⟨z-(u-c),by omega,by omega,?_⟩
    rw [Price.old_of_ge (by omega : c ≤ z-(u-c))]
    omega
  refine ⟨tr.increasing,?_,?_⟩
  · intro i x hi hx
    unfold Scores.copy
    by_cases hxu : x < u
    · rw [tr.input hi (Nat.le_refl _) hxu,Score.copy_internal hxu]
      exact a.diag hi (Nat.lt_trans hxu hu)
    obtain ⟨w,cw,wn,rfl⟩ := old _ (by omega : u ≤ x) hx
    rw [tr.old hi (Nat.le_refl _) wn,Score.copy_old hcu (Nat.le_refl _)]
    exact a.updated_diag hi hu cw wn
  · intro i x y hi hxy hy
    unfold Scores.copy
    by_cases hyu : y < u
    · rw [tr.input hi hxy hyu,Score.copy_internal hyu]
      exact a.reads hi hxy (Nat.lt_trans hyu hu)
    obtain ⟨w,cw,wn,rfl⟩ := old _ (by omega : u ≤ y) hy
    by_cases hxc : x < c
    · have h := tr.old hi (Nat.le_trans (Nat.le_of_lt hxc) cw) wn
      rw [Price.old_of_lt hxc] at h
      rw [h]
      have l := Score.copy_old (D := D i) (k := k) (j := j) (i := i)
        hcu (Nat.le_trans (Nat.le_of_lt hxc) cw)
      rw [Price.old_of_lt hxc] at l
      rw [l]
      exact a.updated_all hi hu hcu (Nat.le_trans (Nat.le_of_lt hxc) cw) wn
    by_cases hxu : x < u
    · rw [tr.cross hi (by omega : c ≤ x) hxu cw wn,Score.copy_cross hcu
        (by omega : c ≤ x) hxu cw]
      exact a.seam hi hu hxu cw wn
    obtain ⟨z,cz,zn,rfl⟩ := old _ (by omega : u ≤ x) (Nat.lt_of_le_of_lt hxy hy)
    rw [Price.old_of_ge cw,Price.old_of_ge cz] at hxy
    have l : z ≤ w := by omega
    rw [tr.old hi l wn, Score.copy_old hcu l]
    exact a.updated hi hu cz l wn

theorem copy_of_eq (hcu : c < u) (hu : u < n)
    (inc : ∀ {x y}, x < y → y < n+(u-c) → g x < g y)
    (eq : ∀ {i x y}, i < r → x ≤ y → y < n+(u-c) →
      F i (g x) (g y) =
        Scores.copy E (f c) (f u) k (B+2*j) i (moved f c u x) (moved f c u y)) :
    Models B r (n+(u-c)) (Scores.copy D c u k j) F g :=
  a.simulate hcu hu (.of_eq a.increasing hcu hu inc eq)

theorem copy (hcu : c < u) (hu : u < n) :
    Models B r (n+(u-c)) (Scores.copy D c u k j)
      (Scores.copy E (f c) (f u) k (B+2*j)) (moved f c u) :=
  a.simulate hcu hu (.canonical a.increasing hcu hu)

end Models

theorem initial (B r n : Nat) :
    Models B r n Scores.initial Scores.initial (fun x => B+2*x) where
  increasing := by intros; omega
  diag := by intros; rfl
  reads := by
    intro i x y hi hxy hy
    exact Reads.exact (Nat.zero_lt_succ _) rfl

theorem initial_of_eq
    (eq : ∀ {i x y}, i < r → x ≤ y → y < n →
      E i (B+2*x) (B+2*y) = B+2*x+1) :
    Models B r n Scores.initial E (fun x => B+2*x) :=
  (initial B r n).transport (by intros; omega) (fun i l h => eq i l h)

end OneY.PairPTO.Scale
