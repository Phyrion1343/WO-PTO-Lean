import OneY.PairPTO.ThresholdStage
import OneY.PairPTO.Reflection

/-!
# The canonical sparse reflection-pair order

A request names its layer, control root, cut and endpoint. It reflects
the entire prefix strictly below the endpoint, asking for all presently
true internal facts and all admissible endpoint facts. A sparse subrequest
is then served by restricting the output. No same-target law, path closure
or lower-layer strengthening is imposed on the resulting table.

As in the full-price construction, zero is absence and `p+1` is the
maximum allowed physical root p. The additional maximum in `copy` matters
for a frozen sender and the old cut: a new template can strengthen an
old edge. Thus positive facts are monotone but not assumed decidable in
the limit.
-/

namespace OneY.PairPTO.Sparse

open Source (Request schedule fair)

def copy (M : Prices) (c u k θ : Nat) : Prices := fun i x y =>
  if y < u then M i x y
  else max
    (if x < c ∨ u ≤ x then
      Price.liftPrice c u (M i (if x < c then x else x-(u-c)) (y-(u-c))) else 0)
    (if y = u ∧ x < u then min (if i < k then u else if i = k then θ else 0) (M i x u)
      else 0)

variable {M : Prices} {n r c u k θ i p x y : Nat}

theorem copy_bound (v : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x+1)
    (cu : c < u) (un : u < n) (ir : i < r) (xy : x < y) (yn : y < n + (u-c)) :
    copy M c u k θ i x y ≤ x+1 := by
  unfold copy
  split
  · exact v ir xy (by omega)
  · apply Nat.max_le.mpr
    constructor
    · split
      · next old =>
        split
        · have := v ir (show x < y-(u-c) by omega) (by omega)
          unfold Price.liftPrice
          split <;> omega
        · have := v ir (show x-(u-c) < y-(u-c) by omega) (by omega)
          unfold Price.liftPrice
          split <;> omega
      · omega
    · split
      · next ret => exact Nat.le_trans (Nat.min_le_right _ _) (v ir ret.2 un)
      · omega

theorem preserve (v : M i x y ≤ x+1) (cu : c < u) (xy : x < y)
    (edge : p+1 ≤ M i x y) :
    Price.old c u p + 1 ≤ copy M c u k θ i (Price.old c u x) (Price.old c u y) := by
  unfold copy
  by_cases lt : y < c
  · rw [Price.old_of_lt lt, Price.old_of_lt (by omega : x < c),
      Price.old_of_lt (by omega : p < c), if_pos (Nat.lt_trans lt cu)]
    exact edge
  rw [Price.old_of_ge (by omega : c ≤ y), if_neg (by omega : ¬y+(u-c)<u)]
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  rw [← Price.liftPrice_succ, Nat.add_sub_cancel]
  by_cases early : x < c
  · rw [Price.old_of_lt early, if_pos (Or.inl early), if_pos early]
    exact Price.liftPrice_mono edge
  · rw [Price.old_of_ge (by omega : c ≤ x), if_pos (Or.inr (by omega : u ≤ x+(u-c))),
      if_neg (by omega : ¬x+(u-c)<c), Nat.add_sub_cancel]
    exact Price.liftPrice_mono edge

structure Stage (r : Nat) where
  width : Nat
  M : Prices
  valid : ∀ {i x y}, i < r → x < y → y < width → M i x y ≤ x+1
  pos : Nat → Nat
  slot : ∀ {x}, x < width → pos x < width
  unique : ∀ {x y}, x < width → y < width → pos x = pos y → x = y
  onto : ∀ {i}, i < width → ∃ x, x < width ∧ pos x = i

namespace Stage

def seed (r : Nat) : Stage r where
  width := 2
  M := Prices.full
  valid := fun _ _ _ => Nat.le_refl _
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

/-- Reuse the permutation of birth names of the full-input construction.
This auxiliary complete table is used solely for its permutation laws. -/
def skeleton : Source.Stage r :=
  ⟨s.width, Prices.full, Prices.full_valid _ _, s.pos, s.slot, s.unique, s.onto⟩

theorem skeleton_edge (h : s.Edge a.k a.p a.c a.u) :
    s.skeleton.Edge a.k a.p a.c a.u :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.le_trans h.2.2.2
    (s.valid h.1 h.2.2.1.2.2 (s.slot h.2.2.1.2.1))⟩

def fire (h : s.Edge a.k a.p a.c a.u) : Stage r where
  width := s.width + (s.pos a.u - s.pos a.c)
  M := copy s.M (s.pos a.c) (s.pos a.u) a.k (s.pos a.p)
  valid := copy_bound s.valid h.2.2.1.2.2 (s.slot h.2.2.1.2.1)
  pos := s.skeleton.newPos a
  slot := (s.skeleton.fire a (s.skeleton_edge a h)).slot
  unique := (s.skeleton.fire a (s.skeleton_edge a h)).unique
  onto := (s.skeleton.fire a (s.skeleton_edge a h)).onto

def next : Stage r :=
  if h : s.Edge a.k a.p a.c a.u then s.fire a h else s

theorem next_width : s.width ≤ (s.next a).width := by
  unfold next
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem pos_old (h : s.Edge a.k a.p a.c a.u) (hx : x < s.width) :
    (s.fire a h).pos x = Price.old (s.pos a.c) (s.pos a.u) (s.pos x) :=
  s.skeleton.pos_old a (s.skeleton_edge a h) hx

theorem next_before (hx : x < s.width) (hy : y < s.width) :
    (s.next a).Before x y ↔ s.Before x y := by
  unfold next
  split
  · next h =>
    have iff := s.skeleton.next_before a hx hy
    rw [Source.Stage.next, dif_pos (s.skeleton_edge a h)] at iff
    exact iff
  · exact Iff.rfl

theorem next_edge (he : s.Edge k p x y) : (s.next a).Edge k p x y := by
  obtain ⟨hk, hp, hxy, pay⟩ := he
  refine ⟨hk, Nat.lt_of_lt_of_le hp (s.next_width a),
    (s.next_before a hxy.1 hxy.2.1).mpr hxy, ?_⟩
  unfold next
  split
  · next h =>
    rw [s.pos_old a h hp, s.pos_old a h hxy.1, s.pos_old a h hxy.2.1]
    exact preserve (s.valid hk hxy.2.2 (s.slot hxy.2.1)) h.2.2.1.2.2 hxy.2.2 pay
  · exact pay

def read (x : Nat) : Nat := s.skeleton.read a x

theorem read_lt (h : s.Edge a.k a.p a.c a.u) (hx : s.Before x a.u) :
    s.read a x < (s.fire a h).width :=
  s.skeleton.read_lt a (s.skeleton_edge a h) hx

theorem pos_read (h : s.Edge a.k a.p a.c a.u) (hx : s.Before x a.u) :
    (s.fire a h).pos (s.read a x) = s.pos x :=
  s.skeleton.pos_read a (s.skeleton_edge a h) hx

theorem read_before (h : s.Edge a.k a.p a.c a.u)
    (hx : s.Before x a.u) (hy : s.Before y a.u) (hxy : s.Before x y) :
    (s.fire a h).Before (s.read a x) (s.read a y) :=
  s.skeleton.read_before a (s.skeleton_edge a h) hx hy hxy

theorem read_below (h : s.Edge a.k a.p a.c a.u) (hx : s.Before x a.u) :
    (s.fire a h).Before (s.read a x) a.c :=
  s.skeleton.read_below a (s.skeleton_edge a h) hx

theorem read_edge (h : s.Edge a.k a.p a.c a.u)
    (hp : s.Before p a.u) (hx : s.Before x a.u) (hy : s.Before y a.u)
    (he : s.Edge i p x y) :
    (s.fire a h).Edge i (s.read a p) (s.read a x) (s.read a y) := by
  refine ⟨he.1, s.read_lt a h hp, s.read_before a h hx hy he.2.2.1, ?_⟩
  rw [s.pos_read a h hp, s.pos_read a h hx, s.pos_read a h hy]
  change _ ≤ copy _ _ _ _ _ _ _ _
  rw [copy, if_pos hy.2.2]
  exact he.2.2.2

theorem read_template (h : s.Edge a.k a.p a.c a.u)
    (hp : s.Before p a.u) (hx : s.Before x a.u) (he : s.Edge i p x a.u)
    (ht : i < a.k ∨ (i = a.k ∧ s.Before p a.p)) :
    (s.fire a h).Edge i (s.read a p) (s.read a x) a.c := by
  refine ⟨he.1, s.read_lt a h hp, s.read_below a h hx, ?_⟩
  rw [s.pos_read a h hp, s.pos_read a h hx, s.pos_old a h h.2.2.1.1,
    Price.old_cut h.2.2.1.2.2]
  change _ ≤ copy _ _ _ _ _ _ _ _
  rw [copy, if_neg (Nat.lt_irrefl _)]
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  rw [if_pos ⟨rfl, hx.2.2⟩]
  refine Nat.le_min.mpr ⟨?_, he.2.2.2⟩
  rcases ht with lo | ⟨eq, lt⟩
  · rw [if_pos lo]
    exact hp.2.2
  · rw [if_neg (by omega : ¬i < a.k), if_pos eq]
    exact lt.2.2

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

theorem edge_mono {s t k p x y : Nat} (h : s ≤ t) (he : (stage r s).Edge k p x y) :
    (stage r t).Edge k p x y := by
  induction h with
  | refl => exact he
  | step _ ih =>
    rw [stage_succ]
    exact Stage.next_edge _ _ ih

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
  have hb := (stage r s).valid hk hxy.2.2 ((stage r s).slot hxy.2.1)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (Nat.le_trans hpay hb)) with e | l
  · exact .inl (Point.ext ((stage r s).unique hp hxy.1 e))
  · exact .inr ⟨s,hp,hxy.1,l⟩

theorem rel_weaken {q : Point r} (h : lt q p) (g : rel k p x y) : rel k q x y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := edge_mono (Nat.le_max_right s t) ht
  exact ⟨max s t,b.1,a.1,b.2.2.1,Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt a.2.2))
    b.2.2.2⟩

def left (r : Nat) : Point r := ⟨0,0,by change 0 < 2; decide⟩
def right (r : Nat) : Point r := ⟨1,0,by change 1 < 2; decide⟩

theorem lt_initial (r : Nat) : lt (left r) (right r) :=
  ⟨0, by change 0 < 2; decide, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

theorem rel_initial (hk : k < r) : rel k (left r) (left r) (right r) :=
  ⟨0,hk,by change 0 < 2; decide,
    ⟨by change 0 < 2; decide,Nat.lt_succ_self _,Nat.lt_succ_self _⟩,Nat.le_refl _⟩


open OneY.RootIndexed

/-- There is one stage at which all the atoms of a finite list
already hold, even if they were added long after the last point was born. -/
theorem common_stage {α : Type} (layer : α → Nat) (p x y : α → Point r)
    (atoms : List α) (h : ∀ d ∈ atoms, rel (layer d) (p d) (x d) (y d)) :
    ∃ t, ∀ d ∈ atoms, (stage r t).Edge (layer d) (p d).name (x d).name (y d).name := by
  induction atoms with
  | nil => exact ⟨0, by simp⟩
  | cons d ds ih =>
    obtain ⟨s, first⟩ := h d (List.mem_cons_self)
    obtain ⟨t, rest⟩ := ih (fun q hq => h q (List.mem_cons_of_mem d hq))
    refine ⟨max s t, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | tail
    · exact edge_mono (Nat.le_max_left _ _) first
    · exact edge_mono (Nat.le_max_right _ _) (rest q tail)

theorem control_time (n : Nat) (start : Nat) (f : Nat → Point r) (k cut : Nat) (p u : Point r) :
    ∃ t, start ≤ t ∧ p.Alive t ∧ u.Alive t ∧ (∀ i, i < n → (f i).Alive t) ∧
      schedule t = ⟨k,p.name,(f cut).name,u.name⟩ := by
  obtain ⟨i,hi⟩ := p.born
  obtain ⟨j,hj⟩ := u.born
  obtain ⟨s,hs⟩ := Point.born_by f n
  obtain ⟨t,ht,e⟩ := fair ⟨k,p.name,(f cut).name,u.name⟩ (max start (max i (max j s)))
  exact ⟨t, by omega, Point.Alive.mono hi (by omega), Point.Alive.mono hj (by omega),
    fun x hx => (hs x hx).mono (by omega), e⟩

theorem reflection (r : Nat) :
    FiniteReflection (@lt r) (fun _ => True) (@rel r) := by
  intro G cut k p u f needs hc hf _ hfu hcPay hval hadm hneed
  obtain ⟨s₀, h₀⟩ := hcPay
  obtain ⟨s₁, h₁⟩ := common_stage (fun d : Atom => d.layer)
    (fun d => f d.root) (fun d => f d.parent) (fun d => f d.child) G.atoms hf.relations
  obtain ⟨s₂, h₂⟩ := common_stage (fun d : TopAtom => d.layer)
    (fun d => f d.root) (fun d => f d.parent) (fun _ => u) needs hneed
  obtain ⟨t,ht,hp,hu,ha,e⟩ := control_time G.size (max s₀ (max s₁ s₂)) f k cut p u
  let a : Request := ⟨k,p.name,(f cut).name,u.name⟩
  let s := stage r t
  have h : s.Edge a.k a.p a.c a.u := edge_mono (by omega : s₀ ≤ t) h₀
  have ef : stage r (t+1) = s.fire a h := stage_fire e h
  have below : ∀ i, i < G.size → s.Before (f i).name a.u :=
    fun i hi => lt_at (ha i hi) hu (hfu i hi)
  let g : Nat → Point r := fun i =>
    if hi : i < G.size then
      ⟨s.read a (f i).name, t+1,
        by rw [ef]; exact s.read_lt a h (below i hi)⟩
    else f i
  have gn : ∀ i, i < G.size → (g i).name = s.read a (f i).name := by
    intro i hi
    unfold g
    erw [dif_pos hi]
    rfl
  refine ⟨g, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hi := Nat.lt_trans hij hj
    refine ⟨t+1, ?_⟩
    rw [ef,gn i hi,gn j hj]
    exact s.read_before a h (below i hi) (below j hj)
      (lt_at (ha i hi) (ha j hj) (hf.ordered i j hij hj))
  · intro d hd
    obtain ⟨le, lt, valid⟩ := G.valid d hd
    have hroot := Nat.lt_of_le_of_lt le (Nat.lt_trans lt valid)
    have hparent := Nat.lt_trans lt valid
    refine ⟨t+1, ?_⟩
    rw [ef,gn d.root hroot,gn d.parent hparent,gn d.child valid]
    exact s.read_edge a h (below _ hroot) (below _ hparent) (below _ valid)
      (edge_mono (by omega : s₁ ≤ t) (h₁ d hd))
  · intro i hi
    have hi' := Nat.lt_trans hi hc
    have hb : s.pos (f i).name < s.pos a.c :=
      (lt_at (ha i hi') (ha _ hc) (hf.ordered i cut hi hc)).2.2
    apply Point.ext
    rw [gn i hi', Stage.read, Source.Stage.read]
    exact if_pos hb
  · intro i hi
    refine ⟨t+1, ?_⟩
    rw [ef,gn i hi]
    exact s.read_below a h (below i hi)
  · intro d hd
    obtain ⟨le, valid⟩ := hval d hd
    have hroot := Nat.lt_of_le_of_lt le valid
    refine ⟨t+1, ?_⟩
    rw [ef,gn d.root hroot,gn d.parent valid]
    refine s.read_template a h (below _ hroot) (below _ valid)
      (edge_mono (by omega : s₂ ≤ t) (h₂ d hd)) ?_
    rcases hadm d hd with low | ⟨eq,_,strict⟩
    · exact .inl low
    · exact .inr ⟨eq,lt_at (ha _ hroot) hp strict⟩

/-- The limit of the fair sparse construction satisfies
the semantic pair clauses, without any hypothesis on its well-foundedness. -/
def pair (r : Nat) : Pair r (@lt r) where
  rel := rel
  left := left r
  right := right r
  ordered := lt_initial r
  shape := rel_shape
  weaken := rel_weaken
  initial := fun _ hk => rel_initial hk
  reflect := reflection r


end OneY.PairPTO.Sparse
