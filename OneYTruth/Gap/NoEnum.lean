import Mathlib.Data.Set.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Excluding an outer enumeration of the head (§9.3)

The background number and ordinal sorts can both be nonstandard. The
minimum principles concern admitted sets. In particular the class of
values of an alleged enumeration is never required to be an admitted
set. Only bounded images are separated. The collapse theorem for an
internal numerical well-order is an explicit input of the background.
-/
namespace OmegaY.PTO.Gap.NoEnum

variable {N O : Type} [LinearOrder N] [LinearOrder O]

abbrev Values (N O : Type) := N → O → Prop

/-- Functional numerical graph, possibly partial. -/
def Single (v : Values N O) : Prop :=
  ∀ ⦃n x y⦄, v n x → v n y → x = y

/-- A graph with precisely the specified range. -/
def Range (v : Values N O) (H : Set O) : Prop :=
  ∀ x, x ∈ H ↔ ∃ n, v n x

/-- A function read from an outer object. No collection principle for
its range in the background is part of this definition. -/
structure ListsHead (f : Values N O) (H : Set O) : Prop where
  total : ∀ n, ∃ x, f n x
  single : Single f
  onto : Range f H

structure Head (O : Type) [LinearOrder O] where
  old : Set O
  down : ∀ ⦃x y⦄, y ∈ old → x < y → x ∈ old
  larger : ∀ x ∈ old, ∃ y ∈ old, x < y

/-- The one-instance least-code principle is applied separately for each
nonempty old ordinal. The catalog need not be a set of the background. -/
structure Catalog (N O : Type) [LinearOrder O] (H : Head O) where
  Code : Type
  [order : LinearOrder Code]
  valid : O → Set Code
  eval : Code → Values N O
  available : ∀ y ∈ H.old, (∃ x, x < y) → (valid y).Nonempty
  least : ∀ y ∈ H.old, (valid y).Nonempty → ∃ c, IsLeast (valid y) c
  single : ∀ y c, c ∈ valid y → Single (eval c)
  range : ∀ y c, c ∈ valid y → Range (eval c) {x | x < y}

variable {H : Head O}

namespace Catalog

variable (E : Catalog N O H)

attribute [local instance] Catalog.order

/-- Code is quantified inside the formula on one pair of numbers.
No sequence of choices of enumeration codes occurs. -/
def read (f : Values N O) (decode : N → N × N) : Values N O :=
  fun n x => ∃ y c, f (decode n).1 y ∧ IsLeast (E.valid y) c ∧ E.eval c (decode n).2 x

variable {f : Values N O} {decode : N → N × N}

omit [LinearOrder N] in
theorem read_single (h : Single f) : Single (E.read f decode) := by
  rintro n x z ⟨y,c,a,p,v⟩ ⟨w,d,b,q,u⟩
  obtain rfl := h a b
  obtain rfl := p.unique q
  exact E.single _ _ p.1 v u

omit [LinearOrder N] in
theorem read_range (h : Range f H.old) (surj : Function.Surjective decode) :
    Range (E.read f decode) H.old := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,l⟩ := H.larger x hx
    obtain ⟨i,fi⟩ := (h y).mp hy
    obtain ⟨c,hc⟩ := E.least y hy (E.available y hy ⟨x,l⟩)
    obtain ⟨j,p⟩ := (E.range y c hc.1 x).mp l
    obtain ⟨n,hn⟩ := surj (i,j)
    refine ⟨n,y,c,?_,hc,?_⟩
    · rw [hn]
      exact fi
    · rw [hn]
      exact p
  · rintro ⟨n,y,c,fi,hc,p⟩
    exact H.down ((h y).mpr ⟨_,fi⟩) ((E.range y c hc.1 _).mpr ⟨_,p⟩)

end Catalog

/-- Our internal well-order test quantifies only over numerical sets
admitted by the background. -/
structure InternalWO (reals : Set (Set N)) (D : Set N) (L : N → N → Prop) : Prop where
  inside : ∀ ⦃i j⦄, L i j → i ∈ D ∧ j ∈ D
  irrefl : ∀ i, ¬ L i i
  trans : ∀ ⦃i j k⦄, L i j → L j k → L i k
  total : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → L i j ∨ L j i
  minima : ∀ A ∈ reals, (∀ i ∈ A, i ∈ D) → A.Nonempty →
    ∃ i ∈ A, ∀ j ∈ A, ¬ L j i

/-- Internally countable means that an admitted partial numerical graph
enumerates exactly the predecessors of the ordinal. -/
def Small (graphs : Set (Values N O)) (b : O) : Prop :=
  ∃ g ∈ graphs, Single g ∧ Range g {x | x < b}

structure Collapse (D : Set N) (L : N → N → Prop) (g : Values N O) (b : O) : Prop where
  single : Single g
  dom : ∀ i, i ∈ D ↔ ∃ x, g i x
  range : Range g {x | x < b}
  pred : ∀ i x, g i x → ∀ y, y < x ↔ ∃ j, L j i ∧ g j y

structure Background (N O : Type) [LinearOrder N] [LinearOrder O] where
  reals : Set (Set N)
  orders : Set (N → N → Prop)
  sets : Set (Set O)
  graphs : Set (Values N O)
  numMin : ∀ A ∈ reals, A.Nonempty → ∃ i, IsLeast A i
  ordMin : ∀ A ∈ sets, A.Nonempty → ∃ x, IsLeast A x
  collapse : ∀ D ∈ reals, ∀ L ∈ orders, InternalWO reals D L →
    ∃ b g, g ∈ graphs ∧ Collapse D L g b

variable (B : Background N O) (V : Values N O)

/-- The least code of a value, expressed without any ordinal choices. -/
def reps : Set N := {i | ∃ x, V i x ∧ ∀ j, V j x → i ≤ j}

def less (i j : N) : Prop :=
  i ∈ reps V ∧ j ∈ reps V ∧ ∃ x y, V i x ∧ V j y ∧ x < y

def bounded (A : Set N) (z : O) : Set O := {x | x ≤ z ∧ ∃ i ∈ A, V i x}

/-- The concrete instances of separation used in either branch. The last
clause uses V to compare values with the collapse on
the representative domain. -/
structure Separation : Prop where
  fibres : ∀ x, (∃ i, V i x) → {i | V i x} ∈ B.reals
  representatives : reps V ∈ B.reals
  comparisons : less V ∈ B.orders
  images : ∀ A ∈ B.reals, ∀ i ∈ A, ∀ z, V i z → bounded V A z ∈ B.sets
  errors : ∀ g ∈ B.graphs, {i | i ∈ reps V ∧ ∃ x, V i x ∧ ¬ g i x} ∈ B.reals


variable {B V}

omit [LinearOrder O] in
theorem rep_unique (single : Single V) {i j : N} {x : O}
    (a : i ∈ reps V) (b : j ∈ reps V) (l : V i x) (r : V j x) : i = j := by
  obtain ⟨u,p,mi⟩ := a
  obtain ⟨v,q,mj⟩ := b
  obtain rfl := single p l
  obtain rfl := single q r
  exact le_antisymm (mi j r) (mj i l)

theorem rep_exists (s : Separation B V) (x : O) (h : ∃ i, V i x) :
    ∃ i ∈ reps V, V i x := by
  obtain ⟨i,a⟩ := B.numMin _ (s.fibres x h) h
  exact ⟨i,⟨x,a.1,fun _ hy => a.2 hy⟩,a.1⟩

theorem less_iff (single : Single V) {i j : N} {x y : O}
    (a : i ∈ reps V) (b : j ∈ reps V) (l : V i x) (r : V j y) :
    less V i j ↔ x < y := by
  constructor
  · rintro ⟨_,_,u,v,pu,pv,h⟩
    rw [single l pu,single r pv]
    exact h
  · exact fun h => ⟨a,b,x,y,l,r,h⟩

/-- Choose a member, separate values bounded by that one, then minimize
the bounded image. This proves internal well-ordering even when V has
no range set. -/
theorem internal (single : Single V) (s : Separation B V) :
    InternalWO B.reals (reps V) (less V) := by
  refine ⟨fun _ _ p => ⟨p.1,p.2.1⟩,?_,?_,?_,?_⟩
  · rintro i ⟨_,_,u,v,l,r,p⟩
    exact p.ne (single l r)
  · rintro i j k ⟨a,_,x,y,l,r,p⟩ ⟨_,c,w,z,u,v,q⟩
    exact ⟨a,c,x,z,l,v,p.trans ((single r u).trans_lt q)⟩
  · intro i a j b ne
    obtain ⟨x,l,mx⟩ := a
    obtain ⟨y,r,my⟩ := b
    -- Reconstruct the representative witnesses for both endpoints.
    have ai : i ∈ reps V := ⟨x,l,mx⟩
    have bj : j ∈ reps V := ⟨y,r,my⟩
    rcases lt_trichotomy x y with p|p|p
    · exact .inl ⟨ai,bj,x,y,l,r,p⟩
    · exact (ne (rep_unique single ai bj l (p.symm ▸ r))).elim
    · exact .inr ⟨bj,ai,y,x,r,l,p⟩
  · rintro A m sub ⟨i,ai⟩
    obtain ⟨z,p,_⟩ := sub i ai
    obtain ⟨x,⟨xz,j,aj,v⟩,least⟩ := B.ordMin _ (s.images A m i ai z p)
      ⟨z,le_rfl,i,ai,p⟩
    refine ⟨j,aj,?_⟩
    rintro t at' ⟨_,_,y,w,py,pw,l⟩
    obtain rfl := single v pw
    exact l.not_ge (least ⟨l.le.trans xz,t,at',py⟩)

theorem pred (s : Separation B V) (single : Single V) (onto : Range V H.old)
    {i : N} {x : O} (a : i ∈ reps V) (v : V i x) (y : O) :
    y < x ↔ ∃ j, less V j i ∧ V j y := by
  constructor
  · intro l
    have hx := (onto x).mpr ⟨i,v⟩
    obtain ⟨j,b,r⟩ := rep_exists s y ((onto y).mp (H.down hx l))
    exact ⟨j,⟨b,a,y,x,r,v,l⟩,r⟩
  · rintro ⟨j,p,r⟩
    exact (less_iff single p.1 a r v).mp p

private theorem cut_eq {x y : O} (iff : ∀ z, z < x ↔ z < y) : x = y :=
  le_antisymm (le_of_not_gt fun l => (lt_irrefl y) ((iff y).mp l))
    (le_of_not_gt fun l => (lt_irrefl x) ((iff x).mpr l))

/-- Compare with the collapse pointwise by the first admitted error. -/
theorem agreement (s : Separation B V) (single : Single V) (onto : Range V H.old)
    {g : Values N O} {b : O} (admit : g ∈ B.graphs)
    (k : Collapse (reps V) (less V) g b) (i : N) (a : i ∈ reps V)
    (x : O) (h : V i x) : g i x := by
  by_contra fail
  obtain ⟨j,⟨aj,y,v,bad⟩,minimal⟩ := (internal single s).minima _ (s.errors g admit)
    (fun _ h => h.1) ⟨i,a,x,h,fail⟩
  obtain ⟨z,r⟩ := (k.dom j).mp aj
  have agree (m : N) (l : less V m j) (u : O) (p : V m u) : g m u := by
    by_contra ne
    exact minimal m ⟨l.1,u,p,ne⟩ l
  have eq : z = y := by
    apply cut_eq
    intro u
    rw [k.pred j z r u,pred s single onto aj v u]
    constructor
    · rintro ⟨m,l,w⟩
      obtain ⟨t,pt,_⟩ := l.1
      exact ⟨m,l,(k.single (agree m l t pt) w) ▸ pt⟩
    · rintro ⟨m,l,w⟩
      exact ⟨m,l,agree m l u w⟩
  exact bad (eq ▸ r)


/-- The comparison yields a single internally countable ordinal outside
the proposed head. No background upper bound on all ranks is assumed. -/
theorem escape (s : Separation B V) (single : Single V) (onto : Range V H.old) :
    ∃ b, Small B.graphs b ∧ b ∉ H.old := by
  obtain ⟨b,g,admit,k⟩ := B.collapse _ s.representatives _ s.comparisons (internal single s)
  refine ⟨b,⟨g,admit,k.single,k.range⟩,?_⟩
  intro h
  obtain ⟨i,a,v⟩ := rep_exists s b ((onto b).mp h)
  exact (lt_irrefl b) ((k.range b).mpr ⟨i,agreement s single onto admit k i a b v⟩)

/-- The two background cases. The second condition quantifies over the
background's own graphs, not over functions in the metatheory. -/
inductive Branch (B : Background N O) (H : Head O) : Prop
  | same (all : ∀ x, x ∈ H.old)
  | cut (Ω : O) (old : ∀ x, x ∈ H.old ↔ x < Ω)
      (countable : ∀ x, Small B.graphs x → x < Ω)

theorem contradiction (branch : Branch B H) (s : Separation B V)
    (single : Single V) (onto : Range V H.old) : False := by
  obtain ⟨b,small,out⟩ := escape s single onto
  cases branch with
  | same all => exact out (all b)
  | cut Ω old countable => exact out ((old b).mpr (countable b small))

def NoEnumeration (outer : Set (Values N O)) (H : Head O) : Prop :=
  ¬ ∃ f ∈ outer, ListsHead f H.old

/-- Apply the paper's two-number expansion of the alleged enumeration. -/
theorem noEnum_pairs {outer : Set (Values N O)} (branch : Branch B H)
    (E : Catalog N O H) (decode : N → N × N) (surj : Function.Surjective decode)
    (sep : ∀ f ∈ outer, ListsHead f H.old → Separation B (E.read f decode)) :
    NoEnumeration outer H := by
  rintro ⟨f,admit,h⟩
  exact contradiction branch (sep f admit h)
    (E.read_single h.single) (E.read_range h.onto surj)

/-- If separation is available for the original graph one can also take
the quotient directly on the indices of f, without a catalog. -/
theorem noEnum_direct {outer : Set (Values N O)} (branch : Branch B H)
    (sep : ∀ f ∈ outer, ListsHead f H.old → Separation B f) : NoEnumeration outer H := by
  rintro ⟨f,admit,h⟩
  exact contradiction branch (sep f admit h) h.single h.onto

/-! ### Deriving all five separation instances

Only one added predicate V occurs. In the first branch it can be
defined by an expanded formula, and in the second by an ordinary
formula with a background set parameter. Quantification over O is
allowed in a test, but separation of ordinal values is bounded.
-/
namespace Tests

variable (B : Background N O)

inductive Formula where
  | numLt (m n : ℕ)
  | ordLt (x y : ℕ)
  | value (n x : ℕ)
  | real (A : B.reals) (n : ℕ)
  | graph (g : B.graphs) (n x : ℕ)
  | neg (p : Formula)
  | conj (p q : Formula)
  | someN (n : ℕ) (p : Formula)
  | someO (x : ℕ) (p : Formula)

variable {B} (V : Values N O)

def eval (σ : ℕ → N) (τ : ℕ → O) : Formula B → Prop
  | .numLt i j => σ i < σ j
  | .ordLt i j => τ i < τ j
  | .value i j => V (σ i) (τ j)
  | .real A i => σ i ∈ A.val
  | .graph g i j => g.val (σ i) (τ j)
  | .neg p => ¬ eval σ τ p
  | .conj p q => eval σ τ p ∧ eval σ τ q
  | .someN i p => ∃ n, eval (Function.update σ i n) τ p
  | .someO i p => ∃ x, eval σ (Function.update τ i x) p

/-- Syntactic separation using only a single extra graph predicate.
The graph itself is not required to belong to B.graphs. -/
structure Scheme (B : Background N O) (V : Values N O) : Prop where
  unary : ∀ (p : Formula B) σ τ, {i | eval V (Function.update σ 0 i) τ p} ∈ B.reals
  binary : ∀ (p : Formula B) σ τ,
    (fun i j => eval V (Function.update (Function.update σ 0 i) 1 j) τ p) ∈ B.orders
  initial : ∀ (p : Formula B) σ τ z,
    {x | x ≤ z ∧ eval V σ (Function.update τ 0 x) p} ∈ B.sets

def rep (i : ℕ) : Formula B :=
  .someO 0 (.conj (.value i 0)
    (.neg (.someN 2 (.conj (.numLt 2 i) (.value 2 0)))))

def compare : Formula B :=
  .conj (rep 0) (.conj (rep 1) (.someO 0 (.someO 1
    (.conj (.value 0 0) (.conj (.value 1 1) (.ordLt 0 1))))))

def error (g : B.graphs) : Formula B :=
  .conj (rep 0) (.someO 0 (.conj (.value 0 0) (.neg (.graph g 0 0))))

def image (A : B.reals) : Formula B :=
  .someN 0 (.conj (.real A 0) (.value 0 0))

theorem rep_eval (σ : ℕ → N) (τ : ℕ → O) (i : ℕ) (hi : i ≠ 2) :
    eval V σ τ (rep (B:=B) i) ↔ σ i ∈ reps V := by
  simp only [rep,eval,Function.update_self,Function.update_of_ne hi]
  constructor
  · rintro ⟨x,h,no⟩
    exact ⟨x,h,fun j l => le_of_not_gt fun p => no ⟨j,p,l⟩⟩
  · rintro ⟨x,h,least⟩
    exact ⟨x,h,fun ⟨j,p,l⟩ => p.not_ge (least j l)⟩

theorem separation [Nonempty N] [Nonempty O] (s : Scheme B V) : Separation B V := by
  obtain ⟨n⟩ := ‹Nonempty N›
  obtain ⟨z⟩ := ‹Nonempty O›
  let σ := fun _ : ℕ => n
  let τ := fun _ : ℕ => z
  constructor
  · intro x _
    simpa only [eval,Function.update_self] using s.unary (.value 0 0) σ (fun _ => x)
  · simpa only [rep_eval V _ _ 0 (by decide),Function.update_self,Set.ofPred_mem_eq]
      using s.unary (rep 0) σ τ
  · unfold less
    simpa (disch := decide) only [compare,eval,rep_eval,Function.update_self,
      Function.update_of_ne] using s.binary compare σ τ
  · intro A a i _ w _
    simpa only [image,eval,Function.update_self,bounded] using s.initial (image ⟨A,a⟩) σ τ w
  · intro g m
    simpa (disch := decide) only [error,eval,rep_eval,Function.update_self,
      Function.update_of_ne] using s.unary (error ⟨g,m⟩) σ τ

end Tests

theorem noEnum [Nonempty N] [Nonempty O] {outer : Set (Values N O)}
    (branch : Branch B H)
    (sep : ∀ f ∈ outer, ListsHead f H.old → Tests.Scheme B f) : NoEnumeration outer H :=
  noEnum_direct branch fun f a h => Tests.separation f (sep f a h)

theorem noEnum_via_pairs [Nonempty N] [Nonempty O] {outer : Set (Values N O)}
    (branch : Branch B H) (E : Catalog N O H)
    (decode : N → N × N) (surj : Function.Surjective decode)
    (sep : ∀ f ∈ outer, ListsHead f H.old → Tests.Scheme B (E.read f decode)) :
    NoEnumeration outer H :=
  noEnum_pairs branch E decode surj fun f a h => Tests.separation _ (sep f a h)

#print axioms Catalog.read_range
#print axioms internal
#print axioms agreement
#print axioms escape
#print axioms Tests.separation
#print axioms noEnum
#print axioms noEnum_via_pairs

end OmegaY.PTO.Gap.NoEnum
