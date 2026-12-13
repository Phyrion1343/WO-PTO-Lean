import OneY.PairPTO.ThresholdLimit

/-!
# Executable presentation of the fair source order

For r positive every natural number occurs as an immutable point name.
An explicit bound is supplied by the repetitions of the public request
(0,0,0,1). The algorithms below stop as soon as enough names exist.
The bound is solely a termination certificate, never an ordinal estimate.
-/

namespace OneY.PairPTO.Source.Code

open Schedule

variable {r i j k p s t : Nat}

def publicTime (i : Nat) : Nat := code 0 (code 0 (code 0 (code 1 i)))

theorem publicTime_spec (i : Nat) : schedule (publicTime i) = ⟨0,0,0,1⟩ := by
  simp only [publicTime,schedule,split_code]

private theorem start_strict (h : i < j) : start i < start j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [start]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · omega
    · have := ih l
      omega

private theorem code_strict (a : Nat) (h : i < j) : code a i < code a j := by
  unfold code
  exact Nat.add_lt_add_right (start_strict (Nat.add_lt_add_left h a)) _

theorem publicTime_strict (h : i < j) : publicTime i < publicTime j :=
  code_strict _ (code_strict _ (code_strict _ (code_strict _ h)))

theorem public_edge (hr : 0 < r) (t : Nat) : (stage r t).Edge 0 0 0 1 := by
  have e : (stage r 0).Edge 0 0 0 1 :=
    ⟨hr,by change 0 < 2; decide,⟨by change 0 < 2; decide,Nat.lt_succ_self _,Nat.lt_succ_self _⟩,
      Nat.le_refl _⟩
  exact (edge_iff (Nat.zero_le t) e.2.1 e.2.2.1.1 e.2.2.1.2.1).mpr e

theorem grow (hr : 0 < r) (i : Nat) :
    (stage r (publicTime i)).width < (stage r (publicTime i + 1)).width := by
  have h := public_edge hr (publicTime i)
  have l := h.2.2.1.2.2
  rw [stage_fire (publicTime_spec i) h]
  change _ < (stage r (publicTime i)).width +
    ((stage r (publicTime i)).pos 1 - (stage r (publicTime i)).pos 0)
  omega

theorem born (hr : 0 < r) (i : Nat) : i < (stage r (publicTime i)).width := by
  induction i with
  | zero =>
    exact Nat.lt_of_lt_of_le (show 0 < (stage r 0).width by change 0 < 2; decide)
      (width_mono (Nat.zero_le _))
  | succ i ih =>
    have inc := grow hr i
    have le := width_mono (r := r) (s := publicTime i + 1) (t := publicTime (i+1))
      (publicTime_strict (Nat.lt_succ_self i))
    omega

def point (hr : 0 < r) (i : Nat) : Point r := ⟨i,publicTime i,born hr i⟩

theorem name_point (hr : 0 < r) (i : Nat) : (point hr i).name = i := rfl

theorem point_name (hr : 0 < r) (x : Point r) : point hr x.name = x := Point.ext rfl

private theorem twice_start (n : Nat) : start n + start n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start,Nat.succ_mul,Nat.mul_succ n (n+1)]
    omega

/-- Use a closed formula for the time bound so evaluating the fuel
does not itself require a long traversal. -/
def index (i j : Nat) : Nat := (i+j)*(i+j+1)/2+i

theorem index_eq (i j : Nat) : index i j = code i j := by
  unfold index code
  have := twice_start (i+j)
  omega

/-- Early termination avoids visiting the full public-time bound. -/
def scan (r i : Nat) : Nat → Nat → Stage r → Stage r
  | 0, _, A => A
  | fuel+1, t, A =>
    if i < A.width then A else scan r i fuel (t+1) (A.next (schedule t))

def inspect (r i : Nat) : Stage r :=
  scan r i (index 0 (index 0 (index 0 (index 1 i)))) 0 (Stage.seed r)

private theorem scan_spec (fuel t : Nat) (h : i < (stage r (t+fuel)).width) :
    ∃ u, scan r i fuel t (stage r t) = stage r u ∧ i < (stage r u).width := by
  induction fuel generalizing t with
  | zero => exact ⟨t,rfl,h⟩
  | succ fuel ih =>
    rw [scan]
    split
    · next lt => exact ⟨t,rfl,lt⟩
    · rw [← stage_succ]
      exact ih (t+1) (by rw [show t+1+fuel = t+(fuel+1) by omega]; exact h)

theorem inspect_spec (hr : 0 < r) (i : Nat) :
    ∃ t, inspect r i = stage r t ∧ i < (stage r t).width := by
  simp only [inspect,index_eq]
  exact scan_spec (publicTime i) 0 (by rw [Nat.zero_add]; exact born hr i)

/-- A single comparison and a single atomic query require bounded searches
on finite diagrams. No choice of stages is performed by the program. -/
def before (r i j : Nat) : Bool :=
  let A := inspect r (max i j)
  decide (A.pos i < A.pos j)

def edge (r k p i j : Nat) : Bool :=
  let A := inspect r (max p (max i j))
  decide (A.Edge k p i j)

theorem before_iff (hr : 0 < r) (i j : Nat) :
    before r i j = true ↔ Source.lt (point hr i) (point hr j) := by
  obtain ⟨t,e,b⟩ := inspect_spec hr (max i j)
  have hi : (point hr i).Alive t := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) b
  have hj : (point hr j).Alive t := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) b
  simp only [before,e,decide_eq_true_eq]
  exact ⟨fun h => ⟨t,hi,hj,h⟩, fun h => (lt_at hi hj h).2.2⟩

theorem edge_iff (hr : 0 < r) (k p i j : Nat) :
    edge r k p i j = true ↔ Source.rel k (point hr p) (point hr i) (point hr j) := by
  obtain ⟨t,e,b⟩ := inspect_spec hr (max p (max i j))
  have hp : (point hr p).Alive t := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) b
  have b' := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) b
  have hi : (point hr i).Alive t := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) b'
  have hj : (point hr j).Alive t := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) b'
  simp only [edge,e,decide_eq_true_eq]
  exact ⟨fun h => ⟨t,h⟩, rel_at hp hi hj⟩

def lt (r i j : Nat) : Prop := before r i j = true
def rel (r k p i j : Nat) : Prop := edge r k p i j = true

instance (r i j : Nat) : Decidable (lt r i j) := inferInstanceAs (Decidable (before r i j = true))
instance (r k p i j : Nat) : Decidable (rel r k p i j) :=
  inferInstanceAs (Decidable (edge r k p i j = true))

theorem lt_iff (hr : 0 < r) (i j : Nat) :
    lt r i j ↔ Source.lt (point hr i) (point hr j) := before_iff hr i j

theorem rel_iff (hr : 0 < r) (k p i j : Nat) :
    rel r k p i j ↔ Source.rel k (point hr p) (point hr i) (point hr j) :=
  edge_iff hr k p i j

theorem lt_name (hr : 0 < r) (x y : Point r) :
    lt r x.name y.name ↔ Source.lt x y := by
  rw [lt_iff hr,point_name,point_name]

theorem rel_name (hr : 0 < r) (k : Nat) (p x y : Point r) :
    rel r k p.name x.name y.name ↔ Source.rel k p x y := by
  rw [rel_iff hr,point_name,point_name,point_name]

theorem irrefl (hr : 0 < r) (i : Nat) : ¬lt r i i :=
  fun h => Source.lt_irrefl _ ((lt_iff hr i i).mp h)

theorem trans (hr : 0 < r) (a : lt r i j) (b : lt r j k) : lt r i k :=
  (lt_iff hr i k).mpr (Source.lt_trans ((lt_iff hr i j).mp a) ((lt_iff hr j k).mp b))

theorem total (hr : 0 < r) (i j : Nat) : lt r i j ∨ i = j ∨ lt r j i := by
  rw [lt_iff hr i j,lt_iff hr j i]
  rcases Source.lt_total (point hr i) (point hr j) with l|e|g
  · exact .inl l
  · exact .inr (.inl (congrArg Point.name e))
  · exact .inr (.inr g)

theorem wellFounded_iff (hr : 0 < r) : WellFounded (lt r) ↔ WellFounded (@Source.lt r) := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    have induct : ∀ i, ∀ x : Point r, x.name = i → Acc (@Source.lt r) x := by
      intro i
      induction i using h.induction with
      | h i ih =>
        intro x e
        subst i
        exact Acc.intro x (fun y hy => ih _ ((lt_name hr y x).mpr hy) y rfl)
    exact induct _ x rfl
  · intro h
    refine ⟨fun i => ?_⟩
    have induct : ∀ x : Point r, Acc (lt r) x.name := by
      intro x
      induction x using h.induction with
      | h x ih =>
        refine Acc.intro _ (fun j hj => ?_)
        exact ih (point hr j) ((lt_name hr (point hr j) x).mp hj)
    exact induct (point hr i)

open RootIndexed

/-- The executable predicates on all of Nat satisfy the original
reflection scheme. Stage and physical-position predicates no longer
occur in its interface. -/
theorem reflection (hr : 0 < r) :
    FiniteReflection (lt r) (fun _ => True) (rel r) := by
  intro G cut k p u f needs hc hf _ hfu hcPay hval hadm hneed
  let F := point hr ∘ f
  have rep : Representation Source.lt (fun _ => True) Source.rel G F := by
    refine ⟨fun _ _ => trivial,fun i j h l => (lt_iff hr _ _).mp (hf.ordered i j h l),?_⟩
    intro e he
    exact (rel_iff hr _ _ _ _).mp (hf.relations e he)
  have adm : ∀ d ∈ needs, Admissible Source.lt k cut (point hr p) F d := by
    intro d hd
    rcases hadm d hd with l|⟨a,b,h⟩
    · exact .inl l
    · exact .inr ⟨a,b,(lt_iff hr _ _).mp h⟩
  obtain ⟨g, hg, fixed, below, facts⟩ := Source.reflection r G cut k (point hr p)
    (point hr u) F needs hc rep trivial
    (fun i hi => (lt_iff hr _ _).mp (hfu i hi)) ((rel_iff hr _ _ _ _).mp hcPay)
    hval adm (fun d hd => (rel_iff hr _ _ _ _).mp (hneed d hd))
  refine ⟨Point.name ∘ g,
    ⟨fun _ _ => trivial,fun i j h l => (lt_name hr _ _).mpr (hg.ordered i j h l),
      fun e he => (rel_name hr _ _ _ _).mpr (hg.relations e he)⟩,
    fun i hi => congrArg Point.name (fixed i hi),?_,?_⟩
  · exact fun i hi => (lt_name hr _ (F cut)).mpr (below i hi)
  · exact fun d hd => (rel_name hr _ _ _ (F cut)).mpr (facts d hd)

def pair (hr : 0 < r) : Pair r (lt r) where
  rel := rel r
  left := 0
  right := 1
  ordered := (lt_iff hr 0 1).mpr (Source.lt_initial r)
  shape := by
    intro k p x y h
    obtain ⟨hk,hp,hxy⟩ := Source.rel_shape ((rel_iff hr _ _ _ _).mp h)
    refine ⟨hk,?_,(lt_iff hr _ _).mpr hxy⟩
    rcases hp with e|l
    · exact .inl (congrArg Point.name e)
    · exact .inr ((lt_iff hr _ _).mpr l)
  weaken := by
    intro k p q x y l e
    exact (rel_iff hr _ _ _ _).mpr (Source.rel_weaken
      ((lt_iff hr _ _).mp l) ((rel_iff hr _ _ _ _).mp e))
  initial := fun _ hk => (rel_iff hr _ _ _ _).mpr (Source.rel_initial hk)
  reflect := reflection hr

end OneY.PairPTO.Source.Code
