import OneYTruth.Gap.Descent
import OneYTruth.Gap.Transfer

/-!
# Reading a well-order proof back through an internal collapse (§10)

Three collections of reals play different roles. The head's reals
embed in the interpreted universe. The original arithmetic reals need
only have representatives in the background containing the collapse.
The number sort can be nonstandard. In particular a background ordinal
need not be externally well-founded.

All statements about collapse construction and existence of the
interpretation are explicit hypotheses. The rank argument uses only
set regularity and one bounded separation formula in the background.
-/
namespace OmegaY.PTO.Gap.Readback
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second Second.Formula Geo
open Nat.Partrec (Code)
open Ordinal

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}

/-- The internal collapse theorem needs minimal elements for admitted
subsets of the numerical domain, not accessibility in the metatheory. -/
def Minima (S : (N → Prop) → Prop) (L : N → N → Prop) : Prop :=
  ∀ A, S A → (∃ x, A x) → ∃ x, A x ∧ ∀ y, L y x → ¬A y

def Extensional (L : N → N → Prop) : Prop :=
  ∀ x y, (∀ z, L z x ↔ L z y) → x = y

theorem extensional {L : N → N → Prop} (lin : IsStrictTotalOrder N L) :
    Extensional L := by
  intro x y e
  exact lin.trichotomous x y (fun h => lin.irrefl x ((e x).mpr h))
    (fun h => lin.irrefl y ((e y).mp h))

theorem minima [Nonempty N] (m : ModelOf paBase W D) {L : N → N → Prop}
    (ti : Induct D L) : Minima D L := by
  rintro A hA ⟨x,hx⟩
  have neg : D (fun i => ¬ A i) := m.closed hA (Definable.predicate W A).neg
  by_contra none
  exact ti _ neg (fun i ih ai => none ⟨i,ai,ih⟩) x hx

/-- A real coding all comparisons via the head's own pair projections. -/
theorem comparison_code [Nonempty N] (m : ModelOf paBase W D) (i : ℕ) :
    ∃ A, D A ∧ ∀ x y, Descent.At W A x y ↔ W i x y := by
  obtain ⟨P,hP⟩ := m.existsSet
  obtain ⟨O,ord,z,s,p,_⟩ := m.pa
  obtain ⟨ord',zero',R,eq⟩ := RawModel.of_raw O ord z s p (m.ti_with hP)
  let A := fun t => W i (R.M.left t) (R.M.right t)
  have a : Ad R.M A := R.relation i R.M.left_fn R.M.right_fn
  rw [Ad,eq] at a
  refine ⟨A,m.closed hP a,fun x y => ?_⟩
  rw [Descent.read R]
  simp only [A,R.M.fst,R.M.snd]

/-- A tiny fragment of bounded separation. Terms use the ordered-pair
operation in addition to variables and parameters. Indices in an
environment are external finite variable names. -/
inductive Term (U : Type) where
  | var (i : ℕ)
  | param (x : U)
  | pair (a b : Term U)

inductive Test (U : Type) where
  | mem (a b : Term U)
  | neg (p : Test U)
  | and (p q : Test U)
  | someIn (i : ℕ) (a : Term U) (p : Test U)

variable {U : Type}
def Term.eval (pair : U → U → U) (σ : ℕ → U) : Term U → U
  | .var i => σ i
  | .param x => x
  | .pair a b => pair (a.eval pair σ) (b.eval pair σ)

def Test.holds (mem : U → U → Prop) (pair : U → U → U) (σ : ℕ → U) : Test U → Prop
  | .mem a b => mem (a.eval pair σ) (b.eval pair σ)
  | .neg p => ¬p.holds mem pair σ
  | .and p q => p.holds mem pair σ ∧ q.holds mem pair σ
  | .someIn i a p => ∃ x, mem x (a.eval pair σ) ∧ p.holds mem pair (Function.update σ i x)

/-- No powerset, replacement, external ordinal indexing, or external
well-foundedness is included in this background interface. -/
structure Background (N : Type) where
  U : Type
  mem : U → U → Prop
  pair : U → U → U
  num : N → U
  omega : U
  numbers : ∀ t, mem t omega ↔ ∃ n, num n = t
  regular : ∀ a, (∃ z, mem z a) → ∃ z, mem z a ∧ ∀ w, mem w z → ¬mem w a
  separate : ∀ (a : U) (p : Test U), ∃ b, ∀ z, mem z b ↔
    mem z a ∧ p.holds mem pair (fun _ => z)

namespace Background
variable (B : Background N)

def represents (P : N → Prop) : Prop := ∃ a, ∀ x, B.mem (B.num x) a ↔ P x

def row (g : B.U) (x : N) (a : B.U) := B.mem (B.pair (B.num x) a) g

/-- A collapse graph belonging to the background, bounded by its
codomain. The only equation used is the predecessor-set equation. -/
structure Collapse (L : N → N → Prop) where
  graph : B.U
  bound : B.U
  total : ∀ x, ∃ a, B.mem a bound ∧ B.row graph x a
  equation : ∀ x a, B.row graph x a → ∀ b, B.mem b a ↔ ∃ y, L y x ∧ B.row graph y b

def failure (A g : B.U) : Test B.U :=
  .someIn 1 (.param B.omega) (.and (.neg (.mem (.var 1) (.param A)))
    (.mem (.pair (.var 1) (.var 0)) (.param g)))

variable {B} {L : N → N → Prop}

theorem Collapse.badImage (k : B.Collapse L) {P : N → Prop} (a : B.represents P) :
    ∃ s, ∀ z, B.mem z s ↔
      B.mem z k.bound ∧ ∃ i, ¬P i ∧ B.row k.graph i z := by
  obtain ⟨A,hA⟩ := a
  obtain ⟨s,hs⟩ := B.separate k.bound (B.failure A k.graph)
  refine ⟨s,fun z => ?_⟩
  rw [hs]
  refine and_congr Iff.rfl ?_
  simp (disch := decide) only [failure,Test.holds,Term.eval,Function.update_self,
    Function.update_of_ne]
  constructor
  · rintro ⟨t,ht,neg,pair⟩
    obtain ⟨i,rfl⟩ := (B.numbers _).mp ht
    exact ⟨i,mt (hA i).mpr neg,pair⟩
  · rintro ⟨i,neg,pair⟩
    exact ⟨_,(B.numbers _).mpr ⟨i,rfl⟩,mt (hA i).mp neg,pair⟩

/-- A failing progressive predicate has a nonempty set of failed ranks.
Regularity supplies a member having no failed predecessor rank. -/
theorem Collapse.induct (k : B.Collapse L) (source : ∀ P, D P → B.represents P) :
    Induct D L := by
  intro P hP prog i
  by_contra fail
  obtain ⟨s,hs⟩ := k.badImage (source P hP)
  obtain ⟨a,ha,ra⟩ := k.total i
  obtain ⟨z,hz,minimal⟩ := B.regular s ⟨a,(hs a).mpr ⟨ha,i,fail,ra⟩⟩
  obtain ⟨_,x,bad,rx⟩ := (hs z).mp hz
  apply bad
  apply prog
  intro y lt
  by_contra h
  obtain ⟨b,hb,rb⟩ := k.total y
  exact minimal b ((k.equation x z rx b).mpr ⟨y,lt,rb⟩) ((hs b).mpr ⟨hb,y,h,rb⟩)

end Background


/-- Membership-preserving inclusion of the small background into the
original one, with transitive image. This permits either a single
inclusion or a two-step inclusion through the intermediate universe. -/
structure Inclusion (A B : Background N) where
  map : A.U → B.U
  nums : ∀ n, map (A.num n) = B.num n
  pairs : ∀ x y, map (A.pair x y) = B.pair (map x) (map y)
  mem : ∀ x y, B.mem (map x) (map y) ↔ A.mem x y
  transitive : ∀ z y, B.mem z (map y) → ∃ x, map x = z

namespace Inclusion
variable {A B C : Background N}

def comp (e : Inclusion A B) (g : Inclusion B C) : Inclusion A C where
  map x := g.map (e.map x)
  nums n := by rw [e.nums,g.nums]
  pairs x y := by rw [e.pairs,g.pairs]
  mem x y := (g.mem _ _).trans (e.mem _ _)
  transitive z y h := by
    obtain ⟨b,rfl⟩ := g.transitive _ _ h
    obtain ⟨x,hx⟩ := e.transitive _ _ ((g.mem _ _).mp h)
    exact ⟨x,congrArg g.map hx⟩

variable (e : Inclusion A B)

theorem row (g : A.U) (x : N) (a : A.U) :
    B.row (e.map g) x (e.map a) ↔ A.row g x a := by
  unfold Background.row
  rw [← e.nums,← e.pairs,e.mem]

include e in
/-- Only forward edges between images of old ranks are needed.
No comparison of arbitrary external ordinals with internal ones occurs. -/
theorem lift {L : N → N → Prop} (k : A.Collapse L) (source : ∀ P, D P → B.represents P) :
    Induct D L := by
  intro P hP prog i
  by_contra fail
  obtain ⟨u,hu⟩ := source P hP
  obtain ⟨s,hs⟩ := B.separate (e.map k.bound) (B.failure u (e.map k.graph))
  have image (z : B.U) : B.mem z s ↔ ∃ a, e.map a = z ∧ A.mem a k.bound ∧
      ∃ x, ¬P x ∧ A.row k.graph x a := by
    rw [hs]
    simp (disch := decide) only [Background.failure,Test.holds,Term.eval,Function.update_self,
      Function.update_of_ne]
    constructor
    · rintro ⟨b,t,ht,bad,r⟩
      obtain ⟨a,rfl⟩ := e.transitive _ _ b
      obtain ⟨x,rfl⟩ := (B.numbers _).mp ht
      exact ⟨a,rfl,(e.mem _ _).mp b,x,mt (hu x).mpr bad,(e.row _ _ _).mp r⟩
    · rintro ⟨a,rfl,b,x,bad,r⟩
      exact ⟨(e.mem _ _).mpr b,_,(B.numbers _).mpr ⟨x,rfl⟩,mt (hu x).mp bad,
        (e.row _ _ _).mpr r⟩
  obtain ⟨a,ha,ra⟩ := k.total i
  obtain ⟨z,hz,minimal⟩ := B.regular s ⟨_,(image _).mpr ⟨a,rfl,ha,i,fail,ra⟩⟩
  obtain ⟨b,rfl,_,x,bad,rx⟩ := (image z).mp hz
  apply bad
  apply prog
  intro y lt
  by_contra h
  obtain ⟨c,hc,rc⟩ := k.total y
  exact minimal _ ((e.mem _ _).mpr ((k.equation x b rx c).mpr ⟨y,lt,rc⟩))
    ((image _).mpr ⟨c,rfl,hc,y,h,rc⟩)

end Inclusion

/-- Head, interpreted universe, and source need not have identical
collections of reals. An equivalence identifies their number sorts. -/
structure Tower (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop)
    (V : ℕ → U → U → Prop) where
  small : (N → Prop) → Prop
  head : ModelOf paBase W small
  e : N ≃ Reduct.Num V
  tests : ∀ i x y, Reduct.Tests V i (e x) (e y) ↔ W i x y
  old : ∀ A, small A → Reduct.Reals V (A ∘ e.symm)
  A : Background N
  B : Background N
  inc : Inclusion A B
  source : ∀ P, D P → B.represents P
  collapse : ∀ C, small C → Minima small (Descent.At W C) →
    Extensional (Descent.At W C) → Nonempty (A.Collapse (Descent.At W C))

namespace Tower
variable {V : ℕ → U → U → Prop} (T : Tower W D V)

theorem entry (A : N → Prop) (i x : N) :
    Descent.At (Reduct.Tests V) (A ∘ T.e.symm) (T.e i) (T.e x) ↔ Descent.At W A i x := by
  unfold Descent.At
  rw [← T.e.exists_congr_right]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,T.tests]

theorem path {L : N → N → Prop} {R : Reduct.Num V → Reduct.Num V → Prop}
    (compat : ∀ x y, L x y → R (T.e x) (T.e y)) (A : N → Prop)
    (h : Descent.Path W L A) : Descent.Path (Reduct.Tests V) R (A ∘ T.e.symm) := by
  intro z
  obtain ⟨i,rfl⟩ := T.e.surjective z
  obtain ⟨x,hx,uniq,j,y,succ,hy,lt⟩ := h i
  refine ⟨T.e x,(T.entry _ _ _).mpr hx,?_,T.e j,T.e y,
    (T.tests _ _ _).mpr succ,(T.entry _ _ _).mpr hy,compat y x lt⟩
  intro t ht
  obtain ⟨u,rfl⟩ := T.e.surjective t
  exact congrArg T.e (uniq u ((T.entry _ _ _).mp ht))

include T in
theorem linear {r : ℕ}
    (lin : IsStrictTotalOrder (Reduct.Num V) (Reduct.Tests V r)) :
    IsStrictTotalOrder N (W r) where
  irrefl x h := lin.irrefl (T.e x) ((T.tests r x x).mpr h)
  trans x y z u v := (T.tests _ _ _).mp (lin.trans (T.e x) (T.e y) (T.e z) ((T.tests _ _ _).mpr u)
    ((T.tests _ _ _).mpr v))
  trichotomous x y u v := T.e.injective (lin.trichotomous (T.e x) (T.e y)
    (mt (T.tests _ _ _).mp u) (mt (T.tests _ _ _).mp v))

theorem head_order [Nonempty N] (c : Code)
    (h : Valid (Reduct.Tests V) (Reduct.Reals V) (Descent.paperWO c)) :
    IsStrictTotalOrder N (W (indexOf c)) ∧ Induct T.small (W (indexOf c)) := by
  obtain ⟨A,a⟩ := T.head.existsSet
  let x := Classical.arbitrary N
  have valid := h (fun _ => T.e x) (fun _ => A ∘ T.e.symm) (fun _ => T.old _ a)
  rw [Descent.paperWO,Real,Descent.noDesc,Real,Descent.descending_real] at valid
  obtain ⟨lin,no⟩ := valid
  simp (disch := decide) only [linearOn,Real,real_all,real_imp,Function.update_self,
    Function.update_of_ne] at lin
  refine ⟨T.linear {irrefl := lin.1,trans := lin.2.1,trichotomous := lin.2.2},?_⟩
  apply (Descent.noDesc_real (ρ := fun _ => x) (η := fun _ => A) T.head _).mp
  rw [Descent.noDesc,Real,Descent.descending_real]
  rintro ⟨P,p,g⟩
  refine no ⟨_,T.old _ p,T.path ?_ _ g⟩
  exact fun i j lt => ⟨trivial,trivial,(T.tests _ _ _).mpr lt.2.2⟩

include T in
theorem back [Nonempty N] (c : Code)
    (h : Valid (Reduct.Tests V) (Reduct.Reals V) (Descent.paperWO c)) :
    Induct D (W (indexOf c)) := by
  obtain ⟨lin,ti⟩ := T.head_order c h
  obtain ⟨C,hC,test⟩ := comparison_code T.head (indexOf c)
  have eq : Descent.At W C = W (indexOf c) := funext fun x => funext fun y => propext (test x y)
  have solve := T.collapse C hC
  rw [eq] at solve
  obtain ⟨k⟩ := solve (minima T.head ti) (extensional lin)
  exact T.inc.lift k T.source

end Tower

/-- The target's WO sentence uses first-order quantification over
the interpreted universe. Set variables in the surrounding proof
calculus do not occur in this formula. -/
def thin (base : Set Formula) := calculus base (fun c => Reduct.tr (Descent.paperWO c))

/-- Countable completeness in the two sorts, specialized to ACA₀. The
surjections enumerate the external Henkin diagram, not the members of
a putative descent. The latter must still have an internal graph. -/
theorem countable_complete {Γ : Set Formula} {p : Formula}
    (h : ∀ {N : Type} [Nonempty N] [Countable N] (W : ℕ → N → N → Prop)
      (D : (N → Prop) → Prop), Countable {A // D A} → ModelOf paBase W D →
        (∀ q ∈ Γ, Valid W D q) → Valid W D p) : Derives aca₀ Γ p := by
  let T : Second.Theory := ⟨Base paBase,wo,Γ⟩
  by_contra no
  have consistent : ¬T.proves p.neg.neg := by
    intro d
    exact no (Second.Theory.prop1 d fun _ k => by simpa using k)
  let t : T.Cond := ⟨p.neg,consistent⟩
  obtain ⟨G,m,dir,full⟩ := meet_dense t Second.Theory.Cond.settles Second.Theory.Cond.dense
  let M : T.Diagram := ⟨G,⟨_,m⟩,dir,full⟩
  letI : Nonempty M.Dom := ⟨M.num 0⟩
  letI : Countable M.Dom := Function.Surjective.countable M.onto
  let list : ℕ → {A // M.domain A} := fun n => ⟨M.set n,M.admits n⟩
  have all : Function.Surjective list := by
    rintro ⟨A,n,rfl⟩
    exact ⟨n,rfl⟩
  have model : ModelOf paBase M.symb M.domain :=
    ⟨⟨_,M.admits 0⟩,fun q b => M.valid_of_proves q (.base b)⟩
  have valid := h M.symb M.domain (Function.Surjective.countable all) model
    (fun q u => M.valid_of_proves q (.hyp u))
  have pos := (M.truth _).mpr (valid M.num M.set M.admits)
  exact (M.has_neg _).mp ⟨t,m,le_refl t⟩ pos

/-- Only the finitely many axioms in the object derivation need to be
interpreted. Even the chosen background may depend on this fragment. -/
def Interprets (axioms Γ : Set Formula) : Prop :=
  ∀ F : Set Formula, F.Finite → F ⊆ axioms →
  ∀ {N : Type} [Nonempty N] [Countable N] (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop),
    Countable {A // D A} → ModelOf paBase W D → (∀ p ∈ Γ, Valid W D p) →
    ∃ (U : Type) (V : ℕ → U → U → Prop) (Z : (U → Prop) → Prop),
      (∃ A, Z A) ∧ (∀ p ∈ F, Valid V Z p) ∧ Nonempty (Tower W D V)

variable {base Δ Γ : Set Formula}

theorem finite {p : Formula} (proof : Derives (thin base) Δ p) :
    ∃ F : Set Formula, F.Finite ∧ F ⊆ base ∪ Δ ∧ Derives (thin ∅) F p := by
  have h : Derives (thin ∅) (base ∪ Δ) p := by
    induction proof with
    | base h => exact .hyp (.inl h)
    | hyp h => exact .hyp (.inr h)
    | rule h _ ih => exact .rule h ih
  exact h.support

theorem transfer (models : Interprets (base ∪ Δ) Γ) {c : Code}
    (pr : Derives (thin base) Δ (Reduct.tr (Descent.paperWO c))) :
    Derives aca₀ Γ (wo c) := by
  obtain ⟨F,fin,sub,proof⟩ := finite pr
  apply countable_complete
  intro N _ _ W D count model hyp
  obtain ⟨U,V,Z,inh,valid,⟨T⟩⟩ := models F fin sub W D count model hyp
  have ok : Reduct.InhabitedSorts V := by
    obtain ⟨A,a⟩ := T.head.existsSet
    obtain ⟨u,hu,_⟩ := T.old _ a
    exact ⟨⟨T.e (Classical.arbitrary N)⟩, u, hu⟩
  have out : Valid V Z (Reduct.tr (Descent.paperWO c)) :=
    sound proof (fun _ h => False.elim h) valid
  have inner := (Reduct.valid_iff inh ok _).mp out
  exact induction_valid (T.back c inner)

/-- The comparison program itself is unchanged throughout the transfer.
No hypothesis of primitive recursiveness beyond the given presentation
is required. -/
theorem proven (models : Interprets (base ∪ Δ) Γ) {P : Presentation}
    (pr : Proven (thin base) Δ P) : Proven aca₀ Γ P :=
  transfer models (c := P.index) pr

theorem spectrum_subset (models : Interprets (base ∪ Δ) Γ) :
    spectrum (thin base) Δ ⊆ spectrum aca₀ Γ := by
  rintro _ ⟨P,h,rfl⟩
  exact ⟨P,proven models h,rfl⟩

theorem upper (models : Interprets (base ∪ Δ) Γ) {α : Ordinal.{0}}
    (bd : α ∈ upperBounds (spectrum aca₀ Γ)) :
    woPTO (thin base) Δ ≤ α :=
  csSup_le' (fun _ h => bd (spectrum_subset models h))

/-- Use the same core and target as the first-order lower comparison.
Each proof has a finite support in Core together with the outer schema.
The supporting dimension is allowed to depend on that support. -/
def Covers (Δ : Set Formula) :=
  ∀ F : Set Formula, F.Finite → F ⊆ (Reduct.Core : Set Formula) ∪ Δ →
    ∃ d : ℕ, Interprets F (theoryAt (d+1))

theorem per_proof (models : Covers Δ) {P : Presentation}
    (pr : Proven Reduct.outer Δ P) :
    ∃ d : ℕ, Proven aca₀ (theoryAt (d+1)) P ∧ P.otp < b (d+2) := by
  obtain ⟨F,fin,sub,p⟩ := finite (base := Reduct.Core) (Δ := Δ)
    (p := Reduct.paper P.index) pr
  obtain ⟨d,m⟩ := models F fin sub
  have h : Proven aca₀ (theoryAt (d+1)) P :=
    proven (base := ∅) (Δ := F) (by simpa using m) p
  exact ⟨d,h,Final.fixed_strict seven d h⟩

theorem fixed_dimension {d : ℕ}
    (models : Interprets ((Reduct.Core : Set Formula) ∪ Δ) (theoryAt (d+1))) :
    woPTO Reduct.outer Δ ≤ b (d+2) ∧ woPTO Reduct.outer Δ < omegaType := by
  have h : woPTO Reduct.outer Δ ≤ b (d+2) := by
    apply upper models
    rintro _ ⟨P,h,rfl⟩
    exact (Final.fixed_strict seven d h).le
  exact ⟨h,h.trans_lt (rho_lt (root _))⟩

/-- A semantic route for the upper half, independent of the operational
route via controlled runs. The hypotheses are still required for the
actual thin Gap theories. -/
theorem comparison (G : ℕ → Set Formula)
    (low : ∀ n r, ∃ i, Derives Reduct.outer (G i) (Reduct.tr (Sentence.scheme (n+1) r)))
    (high : ∀ i, Covers (G i)) :
    (⨆ i, woPTO Reduct.outer (G i)) = omegaType := by
  have bd (i : ℕ) : omegaType ∈ upperBounds (spectrum Reduct.outer (G i)) := by
    rintro _ ⟨P,h,rfl⟩
    obtain ⟨d,_,lt⟩ := per_proof (high i) h
    exact (lt.trans (rho_lt (root _))).le
  have lub : IsLUB (Set.range fun i => woPTO Reduct.outer (G i)) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact csSup_le' (bd i)
    · intro z hz
      apply (seeds_cofinal 2).2
      rintro _ ⟨n,rfl⟩
      apply (fixed_fair_lub (n+1)).2
      rintro _ ⟨r,rfl⟩
      obtain ⟨i,pr⟩ := low n r
      obtain ⟨P,p,l⟩ := Reduct.lower pr
      have w : P.otp ≤ woPTO Reduct.outer (G i) := le_csSup ⟨_,bd i⟩ ⟨P,p,rfl⟩
      exact l.trans (w.trans (hz ⟨i,rfl⟩))
  exact lub.ciSup_eq

#print axioms countable_complete
#print axioms per_proof
#print axioms fixed_dimension
#print axioms comparison
#print axioms comparison_code
#print axioms Background.Collapse.induct
#print axioms Inclusion.lift
#print axioms Tower.head_order
#print axioms Tower.back
#print axioms transfer
#print axioms spectrum_subset
#print axioms upper

end OmegaY.PTO.Gap.Readback
