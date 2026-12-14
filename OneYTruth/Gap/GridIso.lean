import OneYTruth.Gap.Certificates

/-!
# The actual lexicographic grid and its arithmetic certificate (Gap §2.1)

The rank is computed by ordinal positional notation, high coordinates
first. Surjectivity uses ordinal division, including on a limit digit.
This establishes the external arithmetic, without postulating a rank map
inside the thin model.
-/
namespace OmegaY.PTO.Gap.GridIso
open Ordinal OneYTruth.Gap.Clock Certificates
open scoped Ordinal
noncomputable section

abbrev O := Ordinal.{0}
abbrev Below (a : O) := {x : O // x < a}
abbrev Tuple (a : O) (k : ℕ) := Lex (Fin k → Below a)
abbrev Grid (a : O) (k n : ℕ) := Lex (Fin (n+1) × Tuple (a+1) k)

variable {a b i j r s : O} {k n : ℕ}

/-- The leading digit comparison absorbs every legal lower remainder. -/
theorem digit_lt (h : i < j) (l : r < b) : b * i + r < b * j := by
  have x : i + 1 ≤ j := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_iff.mpr h
  exact ((add_lt_add_iff_left _).mpr l).trans_le
    (by rw [← mul_add_one]; exact mul_le_mul_right x _)

def tail (v : Tuple a (k+1)) : Tuple a k := toLex fun i => ofLex v i.succ

def value (a : O) : (k : ℕ) → Tuple a k → O
  | 0, _ => 0
  | k+1, v => a ^ k * (ofLex v 0).val + value a k (tail v)

theorem below (v : Tuple a k) : value a k v < a ^ k := by
  induction k with
  | zero => rw [value,pow_zero]; exact zero_lt_one
  | succ k ih =>
    rw [value,pow_succ]
    exact digit_lt (ofLex v 0).property (ih _)

theorem strict (a : O) (k : ℕ) : StrictMono (value a k) := by
  induction k with
  | zero =>
    intro x y l
    obtain ⟨p,_,_⟩ := l
    exact Fin.elim0 p
  | succ k ih =>
    intro x y l
    obtain ⟨p,pre,h⟩ := l
    rw [value,value]
    cases p using Fin.cases with
    | zero =>
      have e : (ofLex x 0).val < (ofLex y 0).val := h
      exact (digit_lt e (below (tail x))).trans_le le_self_add
    | succ p =>
      have hd : ofLex x 0 = ofLex y 0 := pre 0 (Fin.succ_pos _)
      rw [hd]
      apply (add_lt_add_iff_left _).mpr
      exact ih ⟨p,fun j hj => pre j.succ (Fin.succ_lt_succ_iff.mpr hj),h⟩

theorem power_pos (pos : 0 < a) (k : ℕ) : 0 < a ^ k := by
  rw [← opow_natCast]
  exact opow_pos _ pos

theorem cover (pos : 0 < a) (k : ℕ) {o : O} (l : o < a ^ k) :
    ∃ v, value a k v = o := by
  induction k generalizing o with
  | zero =>
    rw [pow_zero] at l
    exact ⟨toLex (fun i => Fin.elim0 i), (Order.lt_one_iff.mp l).symm⟩
  | succ k ih =>
    rw [pow_succ] at l
    have nz := (power_pos pos k).ne'
    let d : Below a := ⟨o / a ^ k,(lt_mul_iff_div_lt nz).mp l⟩
    obtain ⟨w,e⟩ := ih (Ordinal.mod_lt o nz)
    let v : Tuple a (k+1) := toLex (Fin.cons (α:=fun _ => Below a) d (ofLex w))
    have h : tail v = w := by
      apply ofLex.injective
      funext p
      simp only [tail,v,ofLex_toLex,Fin.cons_succ]
    refine ⟨v,?_⟩
    rw [value,h,e]
    have hd : ofLex v 0 = d := by simp only [v,ofLex_toLex,Fin.cons_zero]
    rw [hd]
    exact Ordinal.div_add_mod _ _

def tuples (pos : 0 < a) (k : ℕ) : Tuple a k ≃o Below (a ^ k) := by
  let f : Tuple a k → Below (a ^ k) := fun v => ⟨value a k v,below v⟩
  have inc : StrictMono f := fun _ _ h => strict a k h
  apply inc.orderIsoOfSurjective f
  intro o
  obtain ⟨v,h⟩ := cover pos k o.property
  exact ⟨v,Subtype.ext h⟩

def width (a : O) (k : ℕ) := (a+1)^k
def length (a : O) (k n : ℕ) := width a k * ((n+1 : ℕ) : O)

theorem width_pos (a : O) (k : ℕ) : 0 < width a k :=
  power_pos (by
    rw [← Order.succ_eq_add_one]
    exact (show 0 ≤ a from bot_le).trans_lt (Order.lt_succ _)) k

def index (w : Grid a k n) : O :=
  width a k * ((ofLex w).1.val : O) + value (a+1) k (ofLex w).2

theorem index_lt (w : Grid a k n) : index w < length a k n :=
  digit_lt (Nat.cast_lt.mpr (ofLex w).1.isLt) (below (ofLex w).2)

theorem index_strict : StrictMono (index (a:=a) (k:=k) (n:=n)) := by
  intro x y h
  rcases Prod.Lex.lt_iff.mp h with l|⟨e,l⟩
  · have p : ((ofLex x).1.val : O) < ((ofLex y).1.val : O) := Nat.cast_lt.mpr l
    exact (digit_lt p (below (ofLex x).2)).trans_le le_self_add
  · unfold index
    rw [e]
    exact (add_lt_add_iff_left _).mpr (strict _ _ l)

theorem index_cover (l : i < length a k n) : ∃ w : Grid a k n, index w = i := by
  have nz := (width_pos a k).ne'
  have q : i / width a k < ((n+1 : ℕ) : O) := (lt_mul_iff_div_lt nz).mp l
  obtain ⟨j,hj⟩ := (lt_omega0.mp (q.trans (natCast_lt_omega0 _)))
  have aj : j < n+1 := Nat.cast_lt.mp (hj ▸ q : (j : O) < ((n+1 : ℕ) : O))
  obtain ⟨u,hu⟩ := cover (a:=a+1) (width_pos a 1 |>.trans_eq (pow_one _)) k
    (Ordinal.mod_lt i nz)
  refine ⟨toLex (⟨j,aj⟩,u),?_⟩
  change width a k * (j : O) + value (a+1) k u = i
  rw [hu,← hj]
  exact Ordinal.div_add_mod _ _

/-- Explicit order isomorphism I_N of the manuscript. -/
def orderIso (a : O) (k n : ℕ) : Grid a k n ≃o Below (length a k n) := by
  let f : Grid a k n → Below (length a k n) := fun w => ⟨index w,index_lt w⟩
  have inc : StrictMono f := fun _ _ h => index_strict h
  apply inc.orderIsoOfSurjective f
  intro o
  obtain ⟨v,h⟩ := index_cover o.property
  exact ⟨v,Subtype.ext h⟩

theorem orderIso_value (w : Grid a k n) : ((orderIso a k n) w).val = index w := rfl

def start (a i : O) := a + ω + ω * i
def u (w : Grid a k n) := start a (index w)
def t (w : Grid a k n) := u w + ω

theorem start_strict (a : O) : StrictMono (start a) :=
  fun _ _ l => (add_lt_add_iff_left _).mpr (mul_lt_mul_of_pos_left l omega0_pos)

theorem t_eq_start (w : Grid a k n) : t w = start a (index w + 1) := by
  unfold t u start
  rw [mul_add_one, ← add_assoc]

theorem u_lt_t (w : Grid a k n) : u w < t w :=
  lt_add_of_pos_right _ omega0_pos

theorem t_le_u_iff (v w : Grid a k n) : t v ≤ u w ↔ v < w := by
  rw [t_eq_start, u, (start_strict a).le_iff_le, ← Order.succ_eq_add_one,
    Order.succ_le_iff, index_strict.lt_iff_lt]

theorem adjacent {v w : Grid a k n} (e : index w = index v + 1) : u w = t v := by
  rw [u, e, t_eq_start]

/-- The ω-blocks concatenate continuously, even at a limit within one digit. -/
theorem limit_union (w : Grid a k n) (h : Order.IsSuccLimit (index w)) :
    IsLUB {c : O | ∃ v : Grid a k n, v < w ∧ t v = c} (u w) := by
  constructor
  · rintro c ⟨v,l,rfl⟩
    exact (t_le_u_iff _ _).mpr l
  · intro z bound
    apply le_of_not_gt
    intro l
    obtain ⟨d,hd,r⟩ := (lt_add_iff_of_isSuccLimit (isSuccLimit_mul_right omega0_pos h)).mp l
    obtain ⟨j,hj,p⟩ := (lt_mul_iff_of_isSuccLimit h).mp hd
    obtain ⟨v,hv⟩ := index_cover (hj.trans (index_lt w))
    have earlier : v < w := index_strict.lt_iff_lt.mp (hv.trans_lt hj)
    have low : z < u v := by
      unfold u start
      rw [hv]
      exact r.trans ((add_lt_add_iff_left _).mpr p)
    exact (low.trans (u_lt_t v)).not_ge (bound ⟨v,earlier,rfl⟩)

section Sum
variable {A B : Type 1} [LinearOrder A] [LinearOrder B]

/-- Concatenate two already indexed domains, shifting the right summand. -/
def sumIso (ea : A ≃o Below a) (eb : B ≃o Below b) :
    (A ⊕ₗ B) ≃o Below (a+b) := by
  let f : (A ⊕ₗ B) → Below (a+b) := fun w =>
    Sum.elim (fun x => ⟨(ea x).val, (ea x).property.trans_le le_self_add⟩)
      (fun y => ⟨a + (eb y).val, (add_lt_add_iff_left _).mpr (eb y).property⟩) (ofLex w)
  have inc : StrictMono f := by
    intro x y l
    cases l with
    | inl l => exact ea.strictMono l
    | inr l =>
      exact (add_lt_add_iff_left a).mpr (show (eb _).val < (eb _).val from eb.strictMono l)
    | sep x y => exact (ea x).property.trans_le le_self_add
  apply inc.orderIsoOfSurjective f
  intro z
  rcases lt_or_ge z.val a with p|p
  · obtain ⟨x,hx⟩ := ea.surjective ⟨z.val,p⟩
    refine ⟨toLex (.inl x),Subtype.ext ?_⟩
    change (ea x).val = z.val
    rw [hx]
  · have sub : z.val - a < b := by
      rw [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le p]
      exact z.property
    obtain ⟨y,hy⟩ := eb.surjective ⟨z.val - a,sub⟩
    refine ⟨toLex (.inr y),Subtype.ext ?_⟩
    change a + (eb y).val = z.val
    rw [hy]
    exact Ordinal.add_sub_cancel_of_le p

end Sum

abbrev Blocks (a : O) (k n : ℕ) := Lex (Grid a k n × Below ω)
abbrev Tagged (a : O) (k n : ℕ) := (Below a ⊕ₗ Below ω) ⊕ₗ Blocks a k n

def blockIso (a : O) (k n : ℕ) : Blocks a k n ≃o Below (ω * length a k n) := by
  let f : Blocks a k n → Below (ω * length a k n) := fun w =>
    ⟨ω * index (ofLex w).1 + (ofLex w).2.val,
      digit_lt (index_lt (ofLex w).1) (ofLex w).2.property⟩
  have inc : StrictMono f := by
    intro x y l
    rcases Prod.Lex.lt_iff.mp l with p|⟨e,p⟩
    · exact (digit_lt (index_strict p) (ofLex x).2.property).trans_le le_self_add
    · change ω * index (ofLex x).1 + (ofLex x).2.val <
        ω * index (ofLex y).1 + (ofLex y).2.val
      rw [e]
      exact (add_lt_add_iff_left _).mpr p
  apply inc.orderIsoOfSurjective f
  intro z
  obtain ⟨w,hw⟩ := index_cover ((lt_mul_iff_div_lt omega0_pos.ne').mp z.property)
  let d : Below ω := ⟨z.val % ω, Ordinal.mod_lt _ omega0_pos.ne'⟩
  refine ⟨toLex (w,d),Subtype.ext ?_⟩
  change ω * index w + z.val % ω = z.val
  rw [hw]
  exact Ordinal.div_add_mod _ _

/-- Include both the initial a-segment and the first ω-block. -/
def clockIso (a : O) (k n : ℕ) : Tagged a k n ≃o Below (start a (length a k n)) :=
  sumIso (sumIso (OrderIso.refl _) (OrderIso.refl _)) (blockIso a k n)

def tag (w : Grid a k n) (d : Below ω) : Tagged a k n := toLex (.inr (toLex (w,d)))

theorem clockIso_value (w : Grid a k n) (d : Below ω) :
    (clockIso a k n (tag w d)).val = u w + d.val := by
  change a + ω + (ω * index w + d.val) = a + ω + ω * index w + d.val
  rw [← add_assoc]

theorem clockIso_start (w : Grid a k n) :
    (clockIso a k n (tag w ⟨0,omega0_pos⟩)).val = u w := by
  rw [clockIso_value]
  exact add_zero _

theorem clockIso_end (w : Grid a k n) :
    IsLUB {c : O | ∃ d : Below ω, (clockIso a k n (tag w d)).val = c} (t w) := by
  constructor
  · rintro c ⟨d,rfl⟩
    rw [clockIso_value]
    exact ((add_lt_add_iff_left _).mpr d.property).le
  · intro z bound
    apply le_of_not_gt
    intro p
    obtain ⟨d,hd,l⟩ := (lt_add_iff_of_isSuccLimit isSuccLimit_omega0).mp p
    exact l.not_ge (bound ⟨⟨d,hd⟩,clockIso_value _ _⟩)

theorem length_lt (h : Head a) (k n : ℕ) : length a k n < (target h k n).val := by
  apply lt_of_le_of_lt (h.grid_bound n)
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) (h.pow_positive k)

theorem clockLength_lt (h : Head a) (pos : 0 < k) (n : ℕ) :
    start a (length a k n) < (target h k n).val := by
  have hl : length a k n < length a k (n+1) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) (width_pos a k)
  have hi := h.clock_bound pos (n+1) hl
  apply lt_of_le_of_lt (le_self_add.trans hi)
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) (h.pow_positive k)

/-- Joint estimate for constructing the three ordered graphs from any
layer ν already containing the parameters. -/
theorem graphBudgets (h : Head a) (pos : 0 < k) (n : ℕ)
    {ν : O} (early : ν < a^k * ω) :
    (ν + ω ^ (2:ℕ) * (a^k + 2) < a^k * ω) ∧
    (ν + ω ^ (2:ℕ) * (length a k n + 2) < a^k * ω) ∧
    (ν + ω ^ (2:ℕ) * (start a (length a k n) + 2) < a^k * ω) := by
  have small := (target h k n).property
  refine ⟨h.prefix_lt pos early ?_,h.prefix_lt pos early ((length_lt h k n).trans small),
    h.prefix_lt pos early ((clockLength_lt h pos n).trans small)⟩
  simpa using h.height_lt (k:=k) 1

variable {X F J V N C : Type} [LinearOrder N]

/-- Place every queried index, both clocks and every tagged point inside
one checked level history. The store assumptions are exactly those of
Certificates.standard_budget. No model-internal history is postulated
by the ordinal computation. -/
theorem standard_certificate (h : Head a) (pos : 0 < k)
    {A : Data (Cut a k) X F J V N} {D : Codes C (Cut a k) X F V}
    (W : A.Store D) (min : W.FirstFailure) (birth : C → O)
    (placed : ∀ i, ∀ c ∈ W.budget i, birth c < ω ^ (2 : ℕ) * (i.val+1)) :
    ∀ n : ℕ, let γ := target h k n;
      (∃ c, birth c < a ^ k * ω ∧ D.last c = γ ∧ A.Check γ (D.read c)) ∧
      (length a k n < γ.val ∧ start a (length a k n) < γ.val) ∧
      (∀ w : Grid a k n, index w < γ.val ∧ u w < γ.val ∧ t w < γ.val) ∧
      (∀ z : Tagged a k n, (clockIso a k n z).val < γ.val) := by
  intro n
  obtain ⟨hist,clock⟩ := standard_budget h pos W min birth placed n
  exact ⟨hist,⟨length_lt h k n,clockLength_lt h pos n⟩,
    fun w => ⟨(index_lt w).trans (length_lt h k n),
      (u_lt_t w).trans (clock _ (index_lt w)),clock _ (index_lt w)⟩,
    fun z => (clockIso a k n z).property.trans (clockLength_lt h pos n)⟩


/-! ## Least-unused enumeration

The order isomorphism is used in the verification only. The test, scan
and update do not mention it, so a model does not need a preexisting
object coding the isomorphism. -/
namespace Enumerate

universe i p
variable {I : Type i} {P : Type p} [LinearOrder I] [LinearOrder P]

abbrev Graph (I : Type i) (P : Type p) := Set (I × P)

def unused (T : Graph I P) (i : I) : Set P :=
  {x | ¬ ∃ j, j < i ∧ (j,x) ∈ T}

def next (T : Graph I P) (i : I) (x : P) : Prop :=
  IsLeast (unused T i) x

/-- A bounded predicate on a candidate graph through a specified index.
It checks the least unused point rule at every place. -/
def check (T : Graph I P) (d : I) : Prop :=
  ∀ i x, (i,x) ∈ T ↔ i ≤ d ∧ next T i x

def scan (pool : Set (Graph I P)) (cut : I → Prop) : Graph I P :=
  {z | ∃ d, cut d ∧ ∃ T ∈ pool, check T d ∧ z ∈ T}

def append (T : Graph I P) (d : I) : Graph I P :=
  {z | z ∈ T ∨ (z.1 = d ∧ next T d z.2)}

variable (e : P ≃o I)

/-- Verification of one step, including nonexhaustion before the length. -/
theorem next_correct (T : Graph I P) (i : I)
    (old : ∀ j, j < i → ∀ x, (j,x) ∈ T ↔ e x = j) (x : P) :
    next T i x ↔ e x = i := by
  have un (y : P) : y ∈ unused T i ↔ i ≤ e y := by
    constructor
    · intro h
      exact le_of_not_gt fun l => h ⟨e y,l,(old _ l y).mpr rfl⟩
    · rintro l ⟨j,hj,hy⟩
      exact l.not_gt (((old j hj y).mp hy).trans_lt hj)
  constructor
  · intro h
    have first : x ≤ e.symm i := h.2 ((un _).mpr (e.apply_symm_apply i).ge)
    exact le_antisymm ((e.le_symm_apply).mp first) ((un x).mp h.1)
  · intro hx
    exact ⟨(un x).mpr hx.ge,fun {y} hy => e.le_iff_le.mp (hx.le.trans ((un y).mp hy))⟩

def wrong (T : Graph I P) (i : I) := ∃ x, ¬ ((i,x) ∈ T ↔ e x = i)

def FirstError (T : Graph I P) (d : I) :=
  (∃ i, i ≤ d ∧ wrong e T i) →
    ∃ i, i ≤ d ∧ wrong e T i ∧ ∀ j, j < i → ¬ wrong e T j

theorem check_iff (T : Graph I P) (d : I) (first : FirstError e T d) :
    check T d ↔ ∀ i x, (i,x) ∈ T ↔ i ≤ d ∧ e x = i := by
  constructor
  · intro h i x
    rw [h]
    by_cases l : i ≤ d
    · suffices ok : ¬ wrong e T i from
        (h i x).symm.trans ((Classical.byContradiction (fun bad => ok ⟨x,bad⟩) :
          (i,x) ∈ T ↔ e x = i).trans (and_iff_right l).symm)
      intro bad
      obtain ⟨j,hj,⟨y,err⟩,prev⟩ := first ⟨i,l,bad⟩
      apply err
      rw [h, and_iff_right hj]
      exact next_correct e _ _ (fun m hm z =>
        Classical.byContradiction (fun b => prev m hm ⟨z,b⟩)) y
    · simp [l]
  · intro h i x
    by_cases l : i ≤ d
    · rw [h, next_correct e T i (fun j hj y =>
        (h j y).trans (and_iff_right (hj.le.trans l)))]
    · rw [h]
      simp [l]

theorem firstError_of_wf [WellFoundedLT I] (T : Graph I P) (d : I) :
    FirstError e T d := by
  intro bad
  let S := {i : I | i ≤ d ∧ wrong e T i}
  have ne : S.Nonempty := bad
  have h := wellFounded_lt.min_mem S ne
  exact ⟨_,h.1,h.2,fun j l w => wellFounded_lt.not_lt_min S
    (show j ∈ S from ⟨l.le.trans h.1,w⟩) l⟩


def Good (budget : I → Set (Graph I P)) (i : I) :=
  ∃ T ∈ budget i, check T i

/-- Only the old-prefix search, one extension, and the final search must
be representable. No claim that the domain contains every external graph. -/
structure Store (I : Type i) (P : Type p) [LinearOrder I] [LinearOrder P] where
  pool : I → Set (Graph I P)
  budget : I → Set (Graph I P)
  finalPool : Set (Graph I P)
  output : Set (Graph I P)
  old : ∀ i j, i < j → budget i ⊆ pool j
  late : ∀ i, budget i ⊆ finalPool
  pack : ∀ i, append (scan (pool i) (fun j => j < i)) i ∈ budget i
  close : scan finalPool (fun _ => True) ∈ output

namespace Store

variable (W : Store I P)

def Minimum : Prop :=
  (∃ i, ¬ Good W.budget i) → ∃ i, ¬ Good W.budget i ∧ ∀ j, j < i → Good W.budget j

def Exact (pool : Set (Graph I P)) (cut : I → Prop) : Prop :=
  ∀ d, cut d → ∀ T ∈ pool, check T d → FirstError e T d

theorem scan_iff (pool : Set (Graph I P)) (cut : I → Prop)
    (ok : Exact e pool cut)
    (cover : ∀ d, cut d → ∃ T ∈ pool, check T d)
    (init : ∀ i j, i ≤ j → cut j → cut i) (i : I) (x : P) :
    (i,x) ∈ scan pool cut ↔ cut i ∧ e x = i := by
  constructor
  · rintro ⟨d,c,T,t,h,u⟩
    obtain ⟨l,eq⟩ := ((check_iff e T d (ok d c T t h)).mp h i x).mp u
    exact ⟨init i d l c,eq⟩
  · rintro ⟨l,eq⟩
    obtain ⟨T,t,h⟩ := cover i l
    exact ⟨i,l,T,t,h,((check_iff e T i (ok i l T t h)).mp h i x).mpr ⟨le_rfl,eq⟩⟩

theorem progress (d : I) (ok : Exact e (W.pool d) (fun j => j < d))
    (prev : ∀ i, i < d → Good W.budget i) : Good W.budget d := by
  let A := scan (W.pool d) (fun j => j < d)
  have eq (i x) : (i,x) ∈ A ↔ i < d ∧ e x = i := by
    apply scan_iff e _ _ ok _ (fun _ _ l h => l.trans_lt h)
    intro j l
    obtain ⟨T,t,h⟩ := prev j l
    exact ⟨T,W.old j d l t,h⟩
  let B := append A d
  have out (i x) : (i,x) ∈ B ↔ i ≤ d ∧ e x = i := by
    change ((i,x) ∈ A ∨ (i = d ∧ next A d x)) ↔ _
    rw [eq,next_correct e A d (fun j hj y => (eq j y).trans (and_iff_right hj))]
    rcases lt_trichotomy i d with l|l|l
    · simp [l,l.ne,l.le]
    · simp [l]
    · simp [l.not_ge,l.ne',l.not_gt]
  refine ⟨B,W.pack d,?_⟩
  intro i x
  by_cases l : i ≤ d
  · rw [out, next_correct e B i (fun j hj y =>
      (out j y).trans (and_iff_right (hj.le.trans l)))]
  · rw [out]
    simp [l]

/-- A complete enumerator is obtained from the bounded prefix operations
using only local induction instances. -/
theorem produce (min : W.Minimum)
    (earlier : ∀ d, Exact e (W.pool d) (fun j => j < d))
    (last : Exact e W.finalPool (fun _ => True)) :
    ∃ T ∈ W.output, ∀ i x, (i,x) ∈ T ↔ e x = i := by
  have all (d : I) : Good W.budget d := by
    by_contra bad
    obtain ⟨i,h,prev⟩ := min ⟨d,bad⟩
    exact h (progress e W i (earlier i) prev)
  refine ⟨_,W.close,fun i x => ?_⟩
  refine (scan_iff e _ _ last ?_ (fun _ _ _ _ => trivial) i x).trans (and_iff_right trivial)
  intro j _
  obtain ⟨T,t,h⟩ := all j
  exact ⟨T,W.late j t,h⟩

theorem produce_of_wf [WellFoundedLT I] :
    ∃ T ∈ W.output, ∀ i x, (i,x) ∈ T ↔ e x = i := by
  refine produce e W ?_ (fun _ _ _ _ _ _ => firstError_of_wf e _ _)
    (fun _ _ _ _ _ => firstError_of_wf e _ _)
  intro bad
  let S := {i : I | ¬ Good W.budget i}
  have ne : S.Nonempty := bad
  exact ⟨_,wellFounded_lt.min_mem S ne, fun j l =>
    Classical.byContradiction (fun b => wellFounded_lt.not_lt_min S (show j ∈ S from b) l)⟩

end Store
end Enumerate

open Enumerate

/-- Observable graphs of all three searches. These assumptions on pools
and closure still need to be checked when an actual thin model is supplied. -/
theorem arithmetic_graphs (h : Head a) (pos : 0 < k) (n : ℕ)
    (B : Store (Below (a^k)) (Tuple a k))
    (G : Store (Below (length a k n)) (Grid a k n))
    (L : Store (Below (start a (length a k n))) (Tagged a k n)) :
    (∃ T ∈ B.output, ∀ i x, (i,x) ∈ T ↔ value a k x = i.val) ∧
    (∃ T ∈ G.output, ∀ i w, (i,w) ∈ T ↔ index w = i.val) ∧
    (∃ T ∈ L.output, (∀ i z, (i,z) ∈ T ↔ (clockIso a k n z).val = i.val) ∧
      (∀ i w d, (i,tag w d) ∈ T ↔ u w + d.val = i.val)) ∧
    (∀ w : Grid a k n, t w < (target h k n).val) := by
  obtain ⟨T,p,v⟩ := Store.produce_of_wf (tuples (omega0_pos.trans h.large) k) B
  obtain ⟨R,q,r⟩ := Store.produce_of_wf (orderIso a k n) G
  obtain ⟨A,f,g⟩ := Store.produce_of_wf (clockIso a k n) L
  have ok (i z) : (i,z) ∈ A ↔ (clockIso a k n z).val = i.val :=
    (g _ _).trans Subtype.ext_iff
  exact ⟨⟨T,p,fun i x => (v i x).trans Subtype.ext_iff⟩,
    ⟨R,q,fun i w => (r i w).trans Subtype.ext_iff⟩,
    ⟨A,f,ok,fun i w d => by rw [ok,clockIso_value]⟩,
    fun w => h.clock_lt pos n (index_lt w)⟩

#print axioms orderIso
#print axioms clockIso
#print axioms limit_union
#print axioms clockIso_end
#print axioms Store.produce
#print axioms arithmetic_graphs
#print axioms graphBudgets
#print axioms standard_certificate

end
end OmegaY.PTO.Gap.GridIso
