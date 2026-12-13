import OneY.PairPTO.SparseCode
import OneY.PairPTO.SparseEmbedding

/-!
# Least coded sparse extensions and the two finite graphs

The finite checks are bounded relative to the given order and atomic
relations and a numbering of their carrier. A witness is sought by
increasing *natural number* code, independently of the target order.
No bound on the first successful code is assumed. A whole finite
history, verifying the least choice at each stage, is itself coded by
one natural number. Both equality and inequality of the resulting map
with a proposed value have existential finite-history tests.
-/

namespace OneY.PairPTO.Sparse.Least

open Source.Schedule (code split split_code)
open Source.Code (publicTime)

/-- Serialization of the first n values in a finite tuple. -/
def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => code (f 0) (pack (fun i => f (i+1)) n)

def entry (c : Nat) : Nat → Nat
  | 0 => (split c).1
  | i+1 => entry (split c).2 i

theorem entry_pack (f : Nat → Nat) {i n : Nat} (h : i < n) : entry (pack f n) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [pack, entry, split_code]
    | succ i =>
      rw [pack, entry, split_code]
      exact ih _ (by omega : i < n)

/-- A countable domain, with junk codes decoded at any chosen point. -/
structure Numbering (X : Type) where
  enc : X → Nat
  dec : Nat → X
  inv : ∀ x, dec (enc x) = x

def natural : Numbering Nat := ⟨id, id, fun _ => rfl⟩

variable {X : Type} {L : X → X → Prop} {r t u a b i : Nat}
    (W : Pair r L) (C : Numbering X)

def label (b i : Nat) : X := C.dec (entry b i)

theorem label_pack (f : Nat → X) {i n : Nat} (h : i < n) :
    label C (pack (C.enc ∘ f) n) i = f i := by
  rw [label, entry_pack _ h, Function.comp_apply, C.inv]

/-- Bounded finite checks of the order and all positive atoms. -/
def Good (t b : Nat) : Prop :=
  let A := stage r t
  (∀ x y : Fin A.width, x.val < y.val → L (label C b x) (label C b y)) ∧
  (∀ k : Fin r, ∀ p x y : Fin A.width, x.val < y.val →
    p.val+1 ≤ A.M k x y → W.rel k (label C b p) (label C b x) (label C b y))

def image (t b i : Nat) : X := label C b ((stage r t).pos i)

def Extends (t a b : Nat) : Prop :=
  Good W C (t+1) b ∧
    ∀ i : Fin (stage r t).width, image (r := r) C (t+1) b i = image (r := r) C t a i

def First (t a b : Nat) : Prop :=
  Extends W C t a b ∧ ∀ c : Fin b, ¬ Extends W C t a c

def seed : Nat := pack (C.enc ∘ (Assignment.seed W).label) 2

/-- A finite computation certificate of t successive least extensions. -/
def History (t h : Nat) : Prop :=
  entry h 0 = seed W C ∧
    ∀ i : Fin t, First W C i (entry h i) (entry h (i.val+1))

section Decidable

variable [DecidableEq X] [DecidableRel L]
  [atoms : ∀ k p x y, Decidable (W.rel k p x y)]

instance (t b : Nat) : Decidable (Good W C t b) := by
  unfold Good
  infer_instance

instance (t a b : Nat) : Decidable (Extends W C t a b) := by
  unfold Extends
  infer_instance

instance (t a b : Nat) : Decidable (First W C t a b) := by
  unfold First
  infer_instance

instance (t h : Nat) : Decidable (History W C t h) := by
  unfold History
  infer_instance

end Decidable

variable {W C}

theorem good_iff : Good W C t b ↔ Maps W (stage r t).width (stage r t).M (label C b) := by
  constructor
  · rintro ⟨ord, pos⟩
    constructor
    · intro x y lt hy
      exact ord ⟨x,Nat.lt_trans lt hy⟩ ⟨y,hy⟩ lt
    · intro k p x y hk lt hy h
      have hx := Nat.lt_trans lt hy
      have bound := (stage r t).valid hk lt hy
      exact pos ⟨k,hk⟩ ⟨p,by omega⟩ ⟨x,hx⟩ ⟨y,hy⟩ lt h
  · intro h
    exact ⟨fun _ y lt => h.ordered lt y.isLt,
      fun k _ _ y lt val => h.positive k.isLt lt y.isLt val⟩

theorem serialize (A : Assignment W (stage r t)) :
    Good W C t (pack (C.enc ∘ A.label) (stage r t).width) := by
  apply good_iff.mpr
  constructor
  · intro x y xy hy
    rw [label_pack _ _ (Nat.lt_trans xy hy), label_pack _ _ hy]
    exact A.maps.ordered xy hy
  · intro k p x y hk xy hy h
    have := (stage r t).valid hk xy hy
    rw [label_pack _ _ (by omega : p < (stage r t).width),
      label_pack _ _ (Nat.lt_trans xy hy), label_pack _ _ hy]
    exact A.maps.positive hk xy hy h

theorem seed_good : Good W C 0 (seed W C) :=
  serialize (t := 0) (C := C) (Assignment.seed W)

theorem extensible (tr : ∀ {x y z}, L x y → L y z → L x z)
    (h : Good W C t a) : ∃ b, Extends W C t a b := by
  let A : Assignment W (stage r t) := ⟨_,good_iff.mp h⟩
  obtain ⟨B, eq⟩ := A.extend tr (Source.schedule t)
  let B' : Assignment W (stage r (t+1)) := B
  let b := pack (C.enc ∘ B'.label) (stage r (t+1)).width
  refine ⟨b, serialize B', ?_⟩
  intro j
  have hj := Nat.lt_of_lt_of_le j.isLt (width_mono (Nat.le_succ t))
  unfold image b
  rw [label_pack _ _ ((stage r (t+1)).slot hj)]
  exact eq j j.isLt

theorem first_exists (tr : ∀ {x y z}, L x y → L y z → L x z)
    (h : Good W C t a) : ∃ b, First W C t a b := by
  obtain ⟨b, ok⟩ := extensible (W := W) (C := C) tr h
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases pre : ∃ j, j < b ∧ Extends W C t a j
    · obtain ⟨j, lt, hj⟩ := pre
      exact ih j lt hj
    · exact ⟨b, ok, fun j good => pre ⟨j,j.isLt,good⟩⟩

theorem First.unique {d : Nat} (h : First W C t a b) (g : First W C t a d) : b = d := by
  rcases Nat.lt_trichotomy b d with lt | eq | gt
  · exact False.elim (g.2 ⟨b,lt⟩ h.1)
  · exact eq
  · exact False.elim (h.2 ⟨d,gt⟩ g.1)

variable {H G : Nat}

theorem History.good (h : History W C t H) (le : i ≤ t) :
    Good W C i (entry H i) := by
  cases i with
  | zero => rw [h.1]; exact seed_good
  | succ i => exact (h.2 ⟨i,le⟩).1.1

theorem History.consistent (h : History W C t H) (g : History W C u G)
    (it : i ≤ t) (iu : i ≤ u) : entry H i = entry G i := by
  induction i with
  | zero => exact h.1.trans g.1.symm
  | succ i ih =>
    have prev := ih (by omega) (by omega)
    have left : First W C i (entry H i) (entry H (i+1)) := h.2 ⟨i,it⟩
    rw [prev] at left
    exact left.unique (g.2 ⟨i,iu⟩)

theorem history_exists (W : Pair r L) (C : Numbering X)
    (tr : ∀ {x y z}, L x y → L y z → L x z) (t : Nat) :
    ∃ H, History W C t H := by
  induction t with
  | zero =>
    exact ⟨pack (fun _ => seed W C) 1, entry_pack _ (by decide : 0 < 1),
      fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ t ih =>
    obtain ⟨H, h⟩ := ih
    obtain ⟨b, hb⟩ := first_exists (W := W) (C := C) tr (h.good (Nat.le_refl _))
    let f := fun i => if i = t+1 then b else entry H i
    let G := pack f (t+2)
    have old : ∀ j, j ≤ t → entry G j = entry H j := by
      intro j hj
      unfold G
      rw [entry_pack _ (by omega : j < t+2)]
      exact if_neg (by omega)
    refine ⟨G, (old 0 (Nat.zero_le _)).trans h.1, ?_⟩
    intro j
    obtain ⟨i,hi⟩ := j
    change First W C i (entry G i) (entry G (i+1))
    rw [old i (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · unfold G
      rw [entry_pack _ (Nat.lt_succ_self _)]
      unfold f
      rw [if_pos rfl]
      exact hb
    · rw [old (i+1) lt]
      exact h.2 ⟨i,lt⟩

/-- Every old point, including one before the cut which was not an
endpoint of any old atom, has its previous image. -/
theorem History.stable (h : History W C t H) (iu : i < (stage r u).width) (ut : u ≤ t) :
    image (r := r) C t (entry H t) i = image (r := r) C u (entry H u) i := by
  have aux : ∀ j, u ≤ j → j ≤ t →
      image (r := r) C j (entry H j) i = image (r := r) C u (entry H u) i := by
    intro j uj
    induction uj with
    | refl => exact fun _ => rfl
    | @step j uj ih =>
      intro jt
      have ij := Nat.lt_of_lt_of_le iu (width_mono uj)
      exact ((h.2 ⟨j,jt⟩).1.2 ⟨i,ij⟩).trans (ih (by omega))
  exact aux t ut (Nat.le_refl _)

theorem History.agree (h : History W C t H) (g : History W C u G)
    (it : i < (stage r t).width) (iu : i < (stage r u).width) :
    image (r := r) C t (entry H t) i = image (r := r) C u (entry G u) i := by
  rcases Nat.le_total u t with le | le
  · rw [h.stable iu le, h.consistent g le (Nat.le_refl u)]
  · rw [g.stable it le, g.consistent h le (Nat.le_refl t)]

variable (W C)

/-- Return the target code of a name from a finite certificate which
covers its guaranteed birth stage. -/
def result (i H : Nat) : Nat :=
  C.enc (image (r := r) C (publicTime i) (entry H (publicTime i)) i)

def accepts (i y H : Nat) : Prop :=
  History W C (publicTime i) H ∧ result (r := r) C i H = y

def rejects (i y H : Nat) : Prop :=
  History W C (publicTime i) H ∧ result (r := r) C i H ≠ y

section Decidable

variable [DecidableEq X] [DecidableRel L]
  [atoms : ∀ k p x y, Decidable (W.rel k p x y)]

instance (i y H : Nat) : Decidable (accepts W C i y H) := by
  unfold accepts
  infer_instance

instance (i y H : Nat) : Decidable (rejects W C i y H) := by
  unfold rejects
  infer_instance

end Decidable

variable (tr : ∀ {x y z}, L x y → L y z → L x z)

/-- Choice here extracts the unique answer given by the finite graph.
Any two successful histories produce the same answer. -/
noncomputable def embedding (i : Nat) : X :=
  let h := Classical.choose (history_exists W C tr (publicTime i))
  image (r := r) C (publicTime i) (entry h (publicTime i)) i

theorem embedding_at (hr : 0 < r) (h : History W C t H) (hi : i < (stage r t).width) :
    embedding W C tr i = image (r := r) C t (entry H t) i :=
  (Classical.choose_spec (history_exists W C tr (publicTime i))).agree h (Code.born hr i) hi

theorem graph (hr : 0 < r) (i y : Nat) :
    C.enc (embedding W C tr i) = y ↔ ∃ H, accepts W C i y H := by
  constructor
  · intro h
    exact ⟨_, Classical.choose_spec (history_exists W C tr (publicTime i)), h⟩
  · rintro ⟨H, h, eq⟩
    rw [embedding_at W C tr hr h (Code.born hr i)]
    exact eq

theorem complement (hr : 0 < r) (i y : Nat) :
    C.enc (embedding W C tr i) ≠ y ↔ ∃ H, rejects W C i y H := by
  constructor
  · intro h
    exact ⟨_, Classical.choose_spec (history_exists W C tr (publicTime i)), h⟩
  · rintro ⟨H, h, ne⟩
    rw [embedding_at W C tr hr h (Code.born hr i)]
    exact ne

include tr in
theorem total_unique (hr : 0 < r) (i : Nat) :
    ∃ y, (∃ H, accepts W C i y H) ∧ ∀ z, (∃ G, accepts W C i z G) → z = y := by
  refine ⟨_, (graph W C tr hr i _).mp rfl, ?_⟩
  exact fun z h => ((graph W C tr hr i z).mpr h).symm

theorem embedding_lt (hr : 0 < r) {x y : Nat} (h : Code.lt r x y) :
    L (embedding W C tr x) (embedding W C tr y) := by
  obtain ⟨t, before⟩ := (Code.lt_iff hr _ _).mp h
  simp only [Code.name_point] at before
  obtain ⟨H, hist⟩ := history_exists W C tr t
  rw [embedding_at W C tr hr hist before.1, embedding_at W C tr hr hist before.2.1]
  exact (good_iff.mp (hist.good (Nat.le_refl _))).ordered before.2.2
    ((stage r t).slot before.2.1)

theorem embedding_rel (hr : 0 < r) {k p x y : Nat} (h : Code.rel r k p x y) :
    W.rel k (embedding W C tr p) (embedding W C tr x) (embedding W C tr y) := by
  obtain ⟨t, hi, hp, before, val⟩ := (Code.rel_iff hr _ _ _ _).mp h
  simp only [Code.name_point] at hp before val
  obtain ⟨H, hist⟩ := history_exists W C tr t
  rw [embedding_at W C tr hr hist hp, embedding_at W C tr hr hist before.1,
    embedding_at W C tr hr hist before.2.1]
  exact (good_iff.mp (hist.good (Nat.le_refl _))).positive hi before.2.2
    ((stage r t).slot before.2.1) val

theorem embedding_iff (hr : 0 < r) (irr : ∀ x, ¬ L x x) {x y : Nat} :
    L (embedding W C tr x) (embedding W C tr y) ↔ Code.lt r x y := by
  refine ⟨fun h => ?_, embedding_lt W C tr hr⟩
  rcases Code.total hr x y with l | rfl | g
  · exact l
  · exact False.elim (irr _ h)
  · exact False.elim (irr _ (tr h (embedding_lt W C tr hr g)))

include W C tr in
theorem wellFounded_of_pair (hr : 0 < r) (wf : WellFounded L) :
    WellFounded (Code.lt r) :=
  ZeroY.wellFounded_of_relation_map (embedding W C tr) (fun h => embedding_lt W C tr hr h) wf

theorem seed_image (hr : 0 < r) (i : Nat) (hi : i < 2) :
    embedding W C tr i = (Assignment.seed W).label i := by
  obtain ⟨H, hist⟩ := history_exists W C tr 0
  rw [embedding_at W C tr hr hist (show i < (stage r 0).width from hi), hist.1]
  exact label_pack C _ hi

theorem embedding_left (hr : 0 < r) : embedding W C tr 0 = W.left :=
  seed_image W C tr hr 0 (by decide)

theorem embedding_right (hr : 0 < r) : embedding W C tr 1 = W.right :=
  seed_image W C tr hr 1 (by decide)

theorem embedding_injective (hr : 0 < r) (irr : ∀ x, ¬ L x x) :
    Function.Injective (embedding W C tr) := by
  intro x y eq
  rcases Code.total hr x y with l | e | g
  · have h := embedding_lt W C tr hr l
    rw [eq] at h
    exact False.elim (irr _ h)
  · exact e
  · have h := embedding_lt W C tr hr g
    rw [eq] at h
    exact False.elim (irr _ h)

section Certificates

variable [DecidableEq X] [DecidableRel L]
  [atoms : ∀ k p x y, Decidable (W.rel k p x y)]

/-- The Boolean case distinction in the checker tests either sign of
the proposed answer, with bounds read only from the finite certificate
and the input. It is relative to the target relations. -/
def check (i y h : Nat) (sign : Bool) : Bool :=
  if sign then decide (accepts W C i y h) else decide (rejects W C i y h)

theorem check_positive (hr : 0 < r) (i y : Nat) :
    C.enc (embedding W C tr i) = y ↔ ∃ h, check W C i y h true = true := by
  simp only [check, ↓reduceIte, decide_eq_true_eq]
  exact graph W C tr hr i y

theorem check_negative (hr : 0 < r) (i y : Nat) :
    C.enc (embedding W C tr i) ≠ y ↔ ∃ h, check W C i y h false = true := by
  simp only [check, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  exact complement W C tr hr i y

end Certificates

/-- The semantic witness clause with a countable carrier and a strict
linear well-order. This statement does not assert a syntactic derivation
in a formal calculus for second-order arithmetic. -/
def HasWitness (r : Nat) : Prop :=
  ∃ (X : Type) (L : X → X → Prop), Nonempty (Numbering X) ∧
    (∀ x, ¬ L x x) ∧ (∀ {x y z}, L x y → L y z → L x z) ∧
    (∀ x y, L x y ∨ x = y ∨ L y x) ∧ WellFounded L ∧ Nonempty (Pair r L)

theorem witness_iff (hr : 0 < r) : HasWitness r ↔ WellFounded (Code.lt r) := by
  constructor
  · rintro ⟨X, L, ⟨C⟩, _, tr, _, wf, ⟨W⟩⟩
    exact wellFounded_of_pair W C tr hr wf
  · intro wf
    exact ⟨Nat, Code.lt r, ⟨natural⟩, Code.irrefl hr, Code.trans hr, Code.total hr, wf,
      ⟨Code.pair hr⟩⟩

end OneY.PairPTO.Sparse.Least
