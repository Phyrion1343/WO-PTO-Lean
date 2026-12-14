import OneYTruth.Gap.Uniform

/-!
# Ranking internal order codes (§7)

The domain X of a code can be a subdomain of a nonstandard number sort.
The index order O need not be externally well-founded. Only specific
instances of induction and least witnesses occur in the interfaces below.
No collection of the ranks as an object of the interpreted theory is used.
-/
namespace OmegaY.PTO.Gap.Rank

variable {X Y O : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder O]

/-- Use the diagonal of a positive-dimensional stage order for the unary
recursion. Rank parameters include the code and the position, so a single
recursion treats all relations simultaneously, including non-well-orders. -/
def diagonal (d : ℕ) (a : O) : Lex (Fin (d+1) → O) := toLex fun _ => a

theorem diagonal_strict (d : ℕ) : StrictMono (diagonal (O:=O) d) :=
  fun _ _ h => ⟨0,fun j l => (Fin.not_lt_zero j l).elim,h⟩

def rankBody {K U : Type} (rel : K → U → U → Prop)
    (_ : O) (p : K × U) (H : O → K × U → Prop) : Prop :=
  ∀ u, rel p.1 u p.2 → ∃ b, H b (p.1,u)

theorem diagonal_rule {d : ℕ} {K U : Type} (rel : K → U → U → Prop)
    (R : Lex (Fin (d+1) → O) → K × U → Prop)
    (sol : ∀ j z, Monotone (ofLex j) →
      (R j z ↔ Uniform.translate (diagonal d) (rankBody rel) j z (Uniform.prev R j))) :
    ∀ a c t, R (diagonal d a) (c,t) ↔
      ∀ u, rel c u t → ∃ b, b < a ∧ R (diagonal d b) (c,u) := by
  have h := Uniform.pullback (diagonal_strict d) (rankBody rel) R
    (fun a z => sol _ z (fun _ _ _ => le_rfl))
  exact fun a c t => h a (c,t)

/-- One induction instance on a code, for a specified predicate. -/
def Induct (P : WithTop X → Prop) : Prop :=
  (∀ t, (∀ u, u < t → P u) → P t) → ∀ t, P t

/-- Adjoining a greatest point costs no extra induction instance. -/
theorem induce_top {P : WithTop X → Prop}
    (ind : (∀ x : X, (∀ u : X, u < x → P u) → P x) → ∀ x : X, P x) :
    Induct P := by
  intro step
  have h : ∀ x : X, P x := by
    apply ind
    intro x ih
    apply step
    intro u l
    obtain ⟨y,rfl,h⟩ := WithTop.lt_iff_exists_coe.mp l
    exact ih y (WithTop.coe_lt_coe.mp h)
  refine WithTop.forall.mpr ⟨step ⊤ ?_,h⟩
  intro u l
  obtain ⟨y,rfl,_⟩ := WithTop.lt_iff_exists_coe.mp l
  exact h y

def Least (R : O → WithTop X → Prop) (t : WithTop X) (a : O) : Prop :=
  R a t ∧ ∀ b, R b t → a ≤ b

def Filled (R : O → WithTop X → Prop) (t : WithTop X) : Prop :=
  ∀ a, Least R t a → ∀ b, b < a → ∃ u, u < t ∧ Least R u b

/-- The (B) instance only binds ordinary positions, even at the new top.
The last two fields are induction instances on explicitly given formulas. -/
structure Code (X O : Type) [LinearOrder X] [LinearOrder O] where
  R : O → WithTop X → Prop
  rule : ∀ a t, R a t ↔ ∀ u, u < t → ∃ b, b < a ∧ R b u
  default : O
  bound : ∀ t : WithTop X,
    (∀ u : X, ∃ b, ↑u < t → R b u) →
      ∃ a, ∀ u : X, ∃ b, b < a ∧ (↑u < t → R b u)
  minimum : ∀ t, (∃ a, R a t) → ∃ a, Least R t a
  totalInd : Induct (fun t => ∃ a, R a t)
  filledInd : Induct (Filled R)

namespace Code
variable (C : Code X O)

theorem total (t : WithTop X) : ∃ a, C.R a t := by
  refine C.totalInd ?_ t
  intro x ih
  have localWitness (u : X) : ∃ b, (u : WithTop X) < x → C.R b u := by
    by_cases l : (u : WithTop X) < x
    · obtain ⟨b,p⟩ := ih u l
      exact ⟨b,fun _ => p⟩
    · exact ⟨C.default,fun h => (l h).elim⟩
  obtain ⟨a,all⟩ := C.bound x localWitness
  refine ⟨a,(C.rule a x).mpr ?_⟩
  intro u l
  obtain ⟨v,rfl,h⟩ := WithTop.lt_iff_exists_coe.mp l
  obtain ⟨b,lt,p⟩ := all v
  exact ⟨b,lt,p h⟩

theorem least_exists (t : WithTop X) : ∃ a, Least C.R t a := C.minimum t (C.total t)

/-- The function abbreviates the unique definable graph in the metatheory. -/
noncomputable def rank (t : WithTop X) : O := (C.least_exists t).choose

theorem least (t : WithTop X) : Least C.R t (C.rank t) := (C.least_exists t).choose_spec

theorem least_iff (t : WithTop X) (a : O) : Least C.R t a ↔ C.rank t = a := by
  constructor
  · intro h
    exact le_antisymm ((C.least t).2 _ h.1) (h.2 _ (C.least t).1)
  · rintro rfl
    exact C.least t

theorem strict : StrictMono C.rank := by
  intro u t l
  obtain ⟨b,hb,e⟩ := (C.rule _ t).mp (C.least t).1 u l
  exact ((C.least u).2 _ e).trans_lt hb

theorem rank_test (a : O) (t : WithTop X) : C.R a t ↔ C.rank t ≤ a := by
  refine ⟨(C.least t).2 a, fun h => (C.rule a t).mpr ?_⟩
  intro u l
  exact ⟨_,(C.strict l).trans_le h,(C.least u).1⟩

theorem filled (t : WithTop X) : Filled C.R t := by
  refine C.filledInd ?_ t
  intro x ih a h b l
  have large : ∃ u, u < x ∧ b ≤ C.rank u := by
    by_contra e
    apply l.not_ge
    apply h.2
    apply (C.rule b x).mpr
    intro u lt
    exact ⟨_,lt_of_not_ge (fun p => e ⟨u,lt,p⟩),(C.least u).1⟩
  obtain ⟨u,m,p⟩ := large
  rcases p.lt_or_eq with lt | eq
  · obtain ⟨v,vu,r⟩ := ih u m _ (C.least u) b lt
    exact ⟨v,vu.trans m,r⟩
  · exact ⟨u,m,(C.least_iff _ _).mpr eq.symm⟩

theorem initial (t : WithTop X) (b : O) :
    b < C.rank t ↔ ∃ u, u < t ∧ C.rank u = b := by
  constructor
  · intro p
    obtain ⟨u,h,e⟩ := C.filled t _ (C.least t) _ p
    exact ⟨u,h,(C.least_iff _ _).mp e⟩
  · rintro ⟨u,l,rfl⟩
    exact C.strict l

noncomputable def rho : O := C.rank ⊤

theorem range_iff (b : O) : b < C.rho ↔ ∃ x : X, C.rank x = b := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := (C.initial ⊤ b).mp h
    obtain ⟨x,rfl,_⟩ := WithTop.lt_iff_exists_coe.mp hu
    exact ⟨x,e⟩
  · rintro ⟨x,rfl⟩
    exact C.strict (WithTop.coe_lt_top x)

/-- One comparison induction on the source. The underlying predicate is
written using least witnesses, so it can be formed before any rank function. -/
def ComparisonInd (D : Code Y O) (f : X → Y) : Prop :=
  let P := fun x : X => ∀ a, Least C.R x a → Least D.R (f x) a
  (∀ x, (∀ u, u < x → P u) → P x) → ∀ x, P x

/-- The cut can be a genuine position or the adjoined largest point. -/
structure Segment (D : Code Y O) (t : WithTop Y) where
  map : X → Y
  strict : StrictMono map
  onto : ∀ y : Y, ↑y < t ↔ ∃ x, map x = y
  ind : C.ComparisonInd D map

private theorem cut_eq {a b : O} (h : ∀ u, u < a ↔ u < b) : a = b :=
  le_antisymm (le_of_not_gt (fun l => (lt_irrefl b) ((h b).mp l)))
    (le_of_not_gt (fun l => (lt_irrefl a) ((h a).mpr l)))

variable {C} {D : Code Y O} {t : WithTop Y}

theorem Segment.below (e : C.Segment D t) (x : X) : ↑(e.map x) < t :=
  (e.onto _).mpr ⟨x,rfl⟩

theorem Segment.agree (e : C.Segment D t) (x : X) : C.rank x = D.rank (e.map x) := by
  have ind : ∀ v : X, (∀ u : X, u < v → ∀ a, Least C.R u a → Least D.R (e.map u) a) →
      ∀ a, Least C.R v a → Least D.R (e.map v) a := by
    intro v ih a hv
    have same (u : X) (l : u < v) : D.rank (e.map u) = C.rank u :=
      (D.least_iff _ _).mp (ih u l _ (C.least u))
    rw [← (C.least_iff _ _).mp hv, D.least_iff]
    apply cut_eq
    intro b
    rw [D.initial,C.initial]
    constructor
    · rintro ⟨w,l,rfl⟩
      obtain ⟨y,rfl,hy⟩ := WithTop.lt_iff_exists_coe.mp l
      obtain ⟨u,rfl⟩ := (e.onto _).mp (hy.trans (e.below v))
      have less := e.strict.lt_iff_lt.mp (WithTop.coe_lt_coe.mp hy)
      exact ⟨u,WithTop.coe_lt_coe.mpr less,(same u less).symm⟩
    · rintro ⟨w,l,rfl⟩
      obtain ⟨u,rfl,hu⟩ := WithTop.lt_iff_exists_coe.mp l
      have less := WithTop.coe_lt_coe.mp hu
      exact ⟨e.map u,WithTop.coe_lt_coe.mpr (e.strict less),same u less⟩
  exact ((D.least_iff _ _).mp (e.ind ind x _ (C.least x))).symm

theorem Segment.rho_eq_rank (e : C.Segment D t) : C.rho = D.rank t := by
  apply cut_eq
  intro b
  rw [C.range_iff,D.initial]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e.map x,e.below x,(e.agree x).symm⟩
  · rintro ⟨u,l,rfl⟩
    obtain ⟨y,rfl,hy⟩ := WithTop.lt_iff_exists_coe.mp l
    obtain ⟨x,rfl⟩ := (e.onto _).mp hy
    exact ⟨x,e.agree x⟩

theorem iso_invariant (e : C.Segment D ⊤) : C.rho = D.rho := e.rho_eq_rank

theorem proper_lt {y : Y} (e : C.Segment D y) : C.rho < D.rho := by
  rw [e.rho_eq_rank]
  exact D.strict (WithTop.coe_lt_top y)

end Code

/-- Many legal codes can represent one ordinal. Nothing is assumed
about the other codes. -/
structure Family (I K O : Type) [LinearOrder I] [LinearOrder O] where
  carrier : K → Type
  order : ∀ c, LinearOrder (carrier c)
  code : ∀ c, @Code (carrier c) O (order c) _
  names : I → K → Prop
  exists_name : ∀ i, ∃ c, names i c
  same : ∀ {i c d}, names i c → names i d →
    Nonempty (@Code.Segment _ _ _ (order c) (order d) _ (code c) (code d) ⊤)
  earlier : ∀ {i j c d}, i < j → names i c → names j d →
    ∃ y : carrier d, Nonempty (@Code.Segment _ _ _ (order c) (order d) _
      (code c) (code d) y)

namespace Family
variable {I K N Z : Type} [LinearOrder I] (s : Family I K O)

def Value (i : I) (a : O) : Prop :=
  ∃ c, s.names i c ∧ @Code.rho _ _ (s.order c) _ (s.code c) = a

theorem value_exists (i : I) : ∃ a, s.Value i a := by
  obtain ⟨c,h⟩ := s.exists_name i
  exact ⟨_,c,h,rfl⟩

theorem value_unique {i : I} {a b : O} (l : s.Value i a) (r : s.Value i b) : a = b := by
  obtain ⟨c,h,rfl⟩ := l
  obtain ⟨d,p,rfl⟩ := r
  obtain ⟨e⟩ := s.same h p
  letI := s.order c
  letI := s.order d
  exact Code.iso_invariant e

/-- Only the unique ordinal value is selected, never a simultaneous
enumeration of the codes as an internal object. -/
noncomputable def rank (i : I) : O := (s.value_exists i).choose

theorem value_iff {i : I} {a : O} : s.Value i a ↔ s.rank i = a :=
  ⟨s.value_unique (s.value_exists i).choose_spec,fun e => e ▸ (s.value_exists i).choose_spec⟩

theorem strict : StrictMono s.rank := by
  intro i j l
  obtain ⟨c,h,hc⟩ := (s.value_exists i).choose_spec
  obtain ⟨d,p,hd⟩ := (s.value_exists j).choose_spec
  obtain ⟨y,⟨e⟩⟩ := s.earlier l h p
  letI := s.order c
  letI := s.order d
  exact hc.symm.trans_lt ((Code.proper_lt e).trans_eq hd)

open Uniform

/-- Instantiate the address pullback without assuming a rank embedding
as a separate input. The translated recursion is still an explicit hypothesis. -/
theorem recursion {k : ℕ} [LinearOrder N] (A : Accum I)
    {cast : N → I} (hc : StrictMono cast)
    (F : Address N I k → Z → (Address N I k → Z → Prop) → Prop)
    (R : Lex (Fin (k+1) → O) → Z → Prop)
    (sol : ∀ j z, Monotone (ofLex j) →
      (R j z ↔ translate (A.stage cast s.rank) F j z (prev R j))) :
    ∃ H, ∀ i z, H i z ↔ F i z (prev H i) :=
  one_recursion A hc s.strict F R sol

end Family

#print axioms diagonal_rule
#print axioms Code.initial
#print axioms Code.iso_invariant
#print axioms Code.proper_lt
#print axioms Family.recursion

end OmegaY.PTO.Gap.Rank
