import OneY.PairPTO.Threshold


/-!
The full-input construction of §1. Requests use immutable birth names.
Each physical table is a finite permutation of an initial segment of names.
A request on names that do not yet exist or are inadmissible does nothing.
The limit needs no well-foundedness assumption in order to satisfy reflection.
-/

namespace OneY.PairPTO.Source



structure Request where
  k : Nat
  p : Nat
  c : Nat
  u : Nat
  deriving DecidableEq, Repr

namespace Schedule

/-- Enumerate diagonals of the lattice in increasing order of i+j. -/
def split : Nat → Nat × Nat
  | 0 => (0, 0)
  | t+1 =>
    let (i,j) := split t
    if j = 0 then (0,i+1) else (i+1,j-1)

def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + n + 1

def code (i j : Nat) : Nat := start (i+j) + i

theorem start_ge (n : Nat) : n ≤ start n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [start]; omega

theorem code_ge (i j : Nat) : j ≤ code i j := by
  unfold code
  have := start_ge (i+j)
  omega

private theorem walk {s n : Nat} (h : split s = (0,n)) (i : Nat) (hi : i ≤ n) :
    split (s+i) = (i,n-i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [← Nat.add_assoc, split, ih (by omega)]
    simp only [if_neg (show ¬ n-i = 0 by omega)]
    congr 1

theorem split_start (n : Nat) : split (start n) = (0,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start, split, walk ih n (Nat.le_refl n)]
    simp

theorem split_code (i j : Nat) : split (code i j) = (i,j) := by
  unfold code
  rw [walk (split_start (i+j)) i (by omega)]
  simp

end Schedule

open Schedule

def schedule (t : Nat) : Request :=
  let (k,t₁) := split t
  let (p,t₂) := split t₁
  let (c,t₃) := split t₂
  let (u,_) := split t₃
  ⟨k,p,c,u⟩

theorem fair (a : Request) (t : Nat) : ∃ s, t ≤ s ∧ schedule s = a := by
  rcases a with ⟨k,p,c,u⟩
  refine ⟨code k (code p (code c (code u t))), ?_, ?_⟩
  · exact Nat.le_trans (code_ge u t) (Nat.le_trans (code_ge c _)
      (Nat.le_trans (code_ge p _) (code_ge k _)))
  · simp only [schedule, split_code]

structure Stage (r : Nat) where
  width : Nat
  M : Prices
  valid : M.Valid r width
  pos : Nat → Nat
  slot : ∀ {x}, x < width → pos x < width
  unique : ∀ {x y}, x < width → y < width → pos x = pos y → x = y
  onto : ∀ {i}, i < width → ∃ x, x < width ∧ pos x = i

variable {r : Nat}

namespace Stage

def seed (r : Nat) : Stage r where
  width := 2
  M := Prices.full
  valid := Prices.full_valid _ _
  pos := id
  slot := id
  unique := fun _ _ h => h
  onto := fun {i} h => ⟨i, h, rfl⟩

def Before (s : Stage r) (x y : Nat) : Prop :=
  x < s.width ∧ y < s.width ∧ s.pos x < s.pos y

def Edge (s : Stage r) (k p x y : Nat) : Prop :=
  k < r ∧ p < s.width ∧ s.Before x y ∧ s.pos p + 1 ≤ s.M k (s.pos x) (s.pos y)

instance (s : Stage r) (k p x y : Nat) : Decidable (s.Edge k p x y) := by
  unfold Edge Before
  infer_instance

variable (s : Stage r) (a : Request)

def newPos (x : Nat) : Nat :=
  if x < s.width then Price.old (s.pos a.c) (s.pos a.u) (s.pos x)
  else s.pos a.c + (x - s.width)

def fire (h : s.Edge a.k a.p a.c a.u) : Stage r where
  width := s.width + (s.pos a.u - s.pos a.c)
  M := Prices.copy s.M (s.pos a.c) (s.pos a.u) a.k (s.pos a.p)
  valid := s.valid.copy h.2.2.1.2.2 (s.slot h.2.2.1.2.1) h.1 h.2.2.2
  pos := s.newPos a
  slot := by
    intro x hx
    have hu := s.slot h.2.2.1.2.1
    unfold newPos
    split
    · next h => exact Price.old_lt (s.slot h)
    · omega
  unique := by
    intro x y hx hy e
    have hcu := h.2.2.1.2.2
    have hu := s.slot h.2.2.1.2.1
    unfold newPos Price.old at e
    by_cases h₁ : x < s.width
    · by_cases h₂ : y < s.width
      · apply s.unique h₁ h₂
        (repeat' split at e) <;> omega
      · (repeat' split at e) <;> omega
    · (repeat' split at e) <;> omega
  onto := by
    intro i hi
    have hcu := h.2.2.1.2.2
    have hu := s.slot h.2.2.1.2.1
    by_cases h₁ : i < s.pos a.c
    · obtain ⟨x,hx,e⟩ := s.onto (show i < s.width by omega)
      exact ⟨x, by omega, by simp only [newPos, if_pos hx, e, Price.old_of_lt h₁]⟩
    by_cases h₂ : i < s.pos a.u
    · refine ⟨s.width + (i - s.pos a.c), by omega, ?_⟩
      unfold newPos
      split <;> omega
    · obtain ⟨x,hx,e⟩ := s.onto (show i - (s.pos a.u - s.pos a.c) < s.width by omega)
      refine ⟨x, by omega, ?_⟩
      simp only [newPos, if_pos hx, e, Price.old]
      split <;> omega

def next : Stage r :=
  if h : s.Edge a.k a.p a.c a.u then s.fire a h else s

theorem next_width : s.width ≤ (s.next a).width := by
  unfold next
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem pos_old (h : s.Edge a.k a.p a.c a.u) {x : Nat} (hx : x < s.width) :
    (s.fire a h).pos x = Price.old (s.pos a.c) (s.pos a.u) (s.pos x) := by
  simp only [fire, newPos, if_pos hx]

theorem next_before {x y : Nat} (hx : x < s.width) (hy : y < s.width) :
    (s.next a).Before x y ↔ s.Before x y := by
  unfold next
  split
  · next h =>
      have hw : s.width ≤ (s.fire a h).width := Nat.le_add_right _ _
      simp only [Before, Nat.lt_of_lt_of_le hx hw, Nat.lt_of_lt_of_le hy hw, hx, hy,
        s.pos_old a h hx, s.pos_old a h hy, true_and]
      constructor
      · intro ho
        unfold Price.old at ho
        split at ho <;> split at ho <;> omega
      · exact Price.old_strict
  · exact Iff.rfl

theorem next_edge {k p x y : Nat} (hp : p < s.width) (hx : x < s.width) (hy : y < s.width) :
    (s.next a).Edge k p x y ↔ s.Edge k p x y := by
  unfold Edge
  rw [s.next_before a hx hy]
  unfold next
  split
  · next h =>
      have hw : s.width ≤ (s.fire a h).width := Nat.le_add_right _ _
      simp only [Nat.lt_of_lt_of_le hp hw, hp, true_and,
        s.pos_old a h hx, s.pos_old a h hy, s.pos_old a h hp]
      constructor
      · rintro ⟨hk, hxy, he⟩
        refine ⟨hk,hxy,?_⟩
        change _ ≤ Prices.copy _ _ _ _ _ _ _ _ at he
        unfold Prices.copy at he
        rw [(s.valid.layer hk).copy_old h.2.2.1.2.2 (Nat.le_of_lt hxy.2.2) (s.slot hy),
          ← Price.liftPrice_succ] at he
        unfold Price.liftPrice at he
        split at he <;> split at he <;> omega
      · rintro ⟨hk, hxy, he⟩
        exact ⟨hk,hxy,(s.valid.layer hk).preserve h.2.2.1.2.2 (Nat.le_of_lt hxy.2.2)
          (s.slot hy) he⟩
  · exact Iff.rfl

end Stage

namespace Stage

variable (s : Stage r) (a : Request)

/-- The name chosen in the reflected complete input. -/
def read (x : Nat) : Nat :=
  if s.pos x < s.pos a.c then x else s.width + (s.pos x - s.pos a.c)

theorem read_lt {x : Nat} (h : s.Edge a.k a.p a.c a.u) (hx : s.Before x a.u) :
    s.read a x < (s.fire a h).width := by
  have hxu := hx.2.2
  have hxn := hx.1
  change _ < s.width + (s.pos a.u - s.pos a.c)
  unfold read
  split <;> omega

theorem pos_read {x : Nat} (h : s.Edge a.k a.p a.c a.u) (hx : s.Before x a.u) :
    (s.fire a h).pos (s.read a x) = s.pos x := by
  unfold read
  split
  · next hc => rw [s.pos_old a h hx.1, Price.old_of_lt hc]
  · change s.newPos a _ = _
    unfold newPos
    split <;> omega

theorem read_before {x y : Nat} (h : s.Edge a.k a.p a.c a.u)
    (hx : s.Before x a.u) (hy : s.Before y a.u) (hxy : s.Before x y) :
    (s.fire a h).Before (s.read a x) (s.read a y) := by
  refine ⟨s.read_lt a h hx, s.read_lt a h hy, ?_⟩
  rw [s.pos_read a h hx, s.pos_read a h hy]
  exact hxy.2.2

theorem read_below {x : Nat} (h : s.Edge a.k a.p a.c a.u) (hx : s.Before x a.u) :
    (s.fire a h).Before (s.read a x) a.c := by
  have hc := h.2.2.1.1
  refine ⟨s.read_lt a h hx, Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _), ?_⟩
  rw [s.pos_read a h hx, s.pos_old a h hc, Price.old_cut h.2.2.1.2.2]
  exact hx.2.2

theorem read_edge {i p x y : Nat} (h : s.Edge a.k a.p a.c a.u)
    (hp : s.Before p a.u) (hx : s.Before x a.u) (hy : s.Before y a.u)
    (he : s.Edge i p x y) :
    (s.fire a h).Edge i (s.read a p) (s.read a x) (s.read a y) := by
  refine ⟨he.1, s.read_lt a h hp, s.read_before a h hx hy he.2.2.1, ?_⟩
  rw [s.pos_read a h hp, s.pos_read a h hx, s.pos_read a h hy]
  change _ ≤ Prices.copy _ _ _ _ _ _ _ _
  unfold Prices.copy
  rw [Price.copy_internal hy.2.2]
  exact he.2.2.2

theorem read_template {i p x : Nat} (h : s.Edge a.k a.p a.c a.u)
    (hp : s.Before p a.u) (hx : s.Before x a.u) (he : s.Edge i p x a.u)
    (ht : i < a.k ∨ (i = a.k ∧ s.Before p a.p)) :
    (s.fire a h).Edge i (s.read a p) (s.read a x) a.c := by
  refine ⟨he.1, s.read_lt a h hp, s.read_below a h hx, ?_⟩
  rw [s.pos_read a h hp, s.pos_read a h hx, s.pos_old a h h.2.2.1.1]
  apply s.valid.template h.2.2.1.2.2 (s.slot h.2.2.1.2.1) h.1 h.2.2.2 hx.2.2 he.2.2.2
  exact ht.imp_right fun e => ⟨e.1,e.2.2.2⟩

end Stage

def stage (r : Nat) : Nat → Stage r
  | 0 => Stage.seed r
  | t+1 => (stage r t).next (schedule t)

theorem stage_succ (r t : Nat) :
    stage r (t+1) = (stage r t).next (schedule t) := by rw [stage]

theorem stage_fire {a : Request} {t : Nat} (ha : schedule t = a)
    (h : (stage r t).Edge a.k a.p a.c a.u) :
    stage r (t+1) = (stage r t).fire a h := by
  rw [stage_succ, ha, Stage.next, dif_pos h]

theorem width_mono {s t : Nat} (h : s ≤ t) :
    (stage r s).width ≤ (stage r t).width := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [stage_succ]; exact Nat.le_trans ih (Stage.next_width _ _)

theorem before_iff {s t x y : Nat} (h : s ≤ t)
    (hx : x < (stage r s).width) (hy : y < (stage r s).width) :
    (stage r t).Before x y ↔ (stage r s).Before x y := by
  induction h with
  | refl => exact Iff.rfl
  | step h ih =>
    rw [stage_succ, Stage.next_before _ _ (Nat.lt_of_lt_of_le hx (width_mono h))
      (Nat.lt_of_lt_of_le hy (width_mono h)), ih]

theorem edge_iff {s t k p x y : Nat} (h : s ≤ t)
    (hp : p < (stage r s).width) (hx : x < (stage r s).width) (hy : y < (stage r s).width) :
    (stage r t).Edge k p x y ↔ (stage r s).Edge k p x y := by
  induction h with
  | refl => exact Iff.rfl
  | step h ih =>
    rw [stage_succ, Stage.next_edge _ _ (Nat.lt_of_lt_of_le hp (width_mono h))
      (Nat.lt_of_lt_of_le hx (width_mono h)) (Nat.lt_of_lt_of_le hy (width_mono h)), ih]

def Point (r : Nat) := { i : Nat // ∃ t, i < (stage r t).width }

namespace Point

def name (x : Point r) : Nat := x.val

theorem born (x : Point r) : ∃ t, x.name < (stage r t).width := x.property

theorem ext {x y : Point r} (h : x.name = y.name) : x = y := Subtype.ext h

def Alive (x : Point r) (t : Nat) : Prop := x.name < (stage r t).width

theorem Alive.mono {x : Point r} {s t : Nat} (h : x.Alive s) (hst : s ≤ t) :
    x.Alive t := Nat.lt_of_lt_of_le h (width_mono hst)

theorem born_by (f : Nat → Point r) (n : Nat) :
    ∃ t, ∀ i, i < n → (f i).Alive t := by
  induction n with
  | zero => exact ⟨0, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := (f n).born
    refine ⟨max s t, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · subst i
      exact Alive.mono ht (Nat.le_max_right _ _)
    · exact (hs i hl).mono (Nat.le_max_left _ _)

end Point

def lt (x y : Point r) : Prop := ∃ t, (stage r t).Before x.name y.name

def rel (k : Nat) (p x y : Point r) : Prop := ∃ t, (stage r t).Edge k p.name x.name y.name

variable {x y z p : Point r} {t k : Nat}

theorem lt_at (hx : x.Alive t) (hy : y.Alive t) (h : lt x y) :
    (stage r t).Before x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (before_iff le hx hy).mp hs
  · exact (before_iff le hs.1 hs.2.1).mpr hs

theorem rel_at (hp : p.Alive t) (hx : x.Alive t) (hy : y.Alive t) (h : rel k p x y) :
    (stage r t).Edge k p.name x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (edge_iff le hp hx hy).mp hs
  · exact (edge_iff le hs.2.1 hs.2.2.1.1 hs.2.2.1.2.1).mpr hs

theorem lt_irrefl (x : Point r) : ¬lt x x := by
  rintro ⟨_,h⟩
  exact Nat.lt_irrefl _ h.2.2

theorem lt_trans (h : lt x y) (g : lt y z) : lt x z := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (before_iff (Nat.le_max_right s t) ht.1 ht.2.1).mpr ht
  exact ⟨max s t,a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩

theorem lt_total (x y : Point r) : lt x y ∨ x = y ∨ lt y x := by
  obtain ⟨s,hs⟩ := x.born
  obtain ⟨t,ht⟩ := y.born
  have a := Nat.lt_of_lt_of_le hs (width_mono (Nat.le_max_left s t))
  have b := Nat.lt_of_lt_of_le ht (width_mono (Nat.le_max_right s t))
  rcases Nat.lt_trichotomy ((stage r (max s t)).pos x.name)
      ((stage r (max s t)).pos y.name) with h | h | h
  · exact .inl ⟨_,a,b,h⟩
  · exact .inr (.inl (Point.ext ((stage r (max s t)).unique a b h)))
  · exact .inr (.inr ⟨_,b,a,h⟩)

theorem rel_shape (h : rel k p x y) : k < r ∧ (p = x ∨ lt p x) ∧ lt x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨hk,hp,hxy,hpay⟩ := hs
  refine ⟨hk, ?_, s, hxy⟩
  have hb := ((stage r s).valid.layer hk).bound hxy.2.2 ((stage r s).slot hxy.2.1)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (Nat.le_trans hpay hb)) with e | l
  · exact .inl (Point.ext ((stage r s).unique hp hxy.1 e))
  · exact .inr ⟨s,hp,hxy.1,l⟩

theorem rel_weaken {q : Point r} (h : lt q p) (g : rel k p x y) : rel k q x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (edge_iff (Nat.le_max_right s t) ht.2.1 ht.2.2.1.1 ht.2.2.1.2.1).mpr ht
  exact ⟨max s t,b.1,a.1,b.2.2.1,Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt a.2.2))
    b.2.2.2⟩

def left (r : Nat) : Point r := ⟨0,0,by change 0 < 2; decide⟩
def right (r : Nat) : Point r := ⟨1,0,by change 1 < 2; decide⟩

theorem lt_initial (r : Nat) : lt (left r) (right r) :=
  ⟨0, by change 0 < 2; decide, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

theorem rel_initial (hk : k < r) : rel k (left r) (left r) (right r) :=
  ⟨0,hk,by change 0 < 2; decide,
    ⟨by change 0 < 2; decide,Nat.lt_succ_self _,Nat.lt_succ_self _⟩,Nat.le_refl _⟩

end OneY.PairPTO.Source
