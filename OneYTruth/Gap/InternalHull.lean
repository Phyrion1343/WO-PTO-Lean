import OneYTruth.Gap.Transfer
import OneYTruth.Gap.NoEnum
import OneYTruth.OmegaPTO.FormulaRaw
import OneYTruth.OmegaPTO.Transport

/-!
# Positive and negative witness closure with internal tuple widths

The order of widths and the endpoint order may both be ill-founded
externally. Only the dimension and the number of bands are standard.
The quantifiers over diagrams and tuples are restricted to the given
code carriers. We use minima for two specific types of separated sets,
never accessibility or a metatheoretic induction over either order.
-/
namespace OmegaY.PTO.Gap.InternalHull
open OmegaY.Keys
variable {N X : Type} [LinearOrder N] [LinearOrder X] {K r : ℕ}

abbrev Profile (K r : ℕ) (X : Type) := Lex (Fin r × Key K X)
abbrev Price (i : Fin r) (q : Key K X) : Profile K r X := toLex (i,q)
abbrev Ix (n : N) := Set.Iio n
abbrev Tuple (n : N) (X : Type) := Ix n → X
abbrev Form (K : ℕ) (n : N) := Fin K → Option (Ix n)
abbrev Rel (K r : ℕ) (X : Type) := Profile K r X → X → X → Prop

variable {n : N} {f g : Tuple n X} {δ a x : X}
  {R : Rel K r X} {p q : Profile K r X}

def value (t : Form K n) (f : Tuple n X) : Key K X :=
  toLex fun i => match t i with
    | none => ⊤
    | some y => ↑(f y)

/-- The diagram is independent of the labels. There is no designated
vertex for the cut in this syntax. -/
structure Diagram (K r : ℕ) (n : N) where
  inner : Fin r → Form K n → Ix n → Ix n → Prop
  ends : Fin r → Form K n → Ix n → Prop

structure Syntax (N X : Type) [LinearOrder N] (K r : ℕ) where
  tuples : ∀ n : N, Tuple n X → Prop
  diagrams : ∀ n : N, Diagram K r n → Prop

variable {S : Syntax N X K r} {d : Diagram K r n}

def Low (f : Tuple n X) (b : X) := ∀ i, f i < b

def Below (d : Diagram K r n) (f : Tuple n X) (p : Profile K r X) :=
  ∀ j t u, d.ends j t u → Price j (value t f) < p

def Freeze (x : X) (f g : Tuple n X) := ∀ i, f i < x → g i = f i

structure Holds (S : Syntax N X K r) (R : Rel K r X) (d : Diagram K r n)
    (f : Tuple n X) (b : X) : Prop where
  code : S.tuples n f
  mono : StrictMono f
  low : Low f b
  inner : ∀ j t u v, d.inner j t u v → R (Price j (value t f)) (f u) (f v)
  ends : ∀ j t u, d.ends j t u → R (Price j (value t f)) (f u) b

def Answer (S : Syntax N X K r) (R : Rel K r X) (d : Diagram K r n)
    (f : Tuple n X) (x : X) :=
  ∃ g, Holds S R d g x ∧ Freeze x f g

def Request (S : Syntax N X K r) (R : Rel K r X) (p : Profile K r X) (x b : X) :=
  ∀ (m : N) (D : Diagram K r m), S.diagrams m D →
    ∀ h, Holds S R D h b → Below D h p → Answer S R D h x

/-- A check of the bounded row recurrence for an already supplied
history. No initial edge, closed point or agreement is assumed. -/
def Rows (S : Syntax N X K r) (R : Rel K r X) (a : X) :=
  ∀ b, b ≤ a → ∀ p x,
    R p x b ↔ x < b ∧ Fits (ofLex p).2 x ∧ Request S R p x b

variable (rows : Rows S R a)

theorem Rows.shape {b : X} (rows : Rows S R a) (h : b ≤ a) (edge : R p x b) :
    x < b ∧ Fits (ofLex p).2 x :=
  ⟨((rows b h p x).mp edge).1,((rows b h p x).mp edge).2.1⟩

theorem Rows.weaken {b : X} (rows : Rows S R a) (h : b ≤ a)
    (edge : R q x b) (le : p ≤ q) (fit : Fits (ofLex p).2 x) : R p x b := by
  obtain ⟨lt,_,r⟩ := (rows b h q x).mp edge
  refine (rows b h p x).mpr ⟨lt,fit,?_⟩
  intro m D ok t inst sub
  exact r m D ok t inst (fun j s u e => (sub j s u e).trans_le le)

/-- The first selector is given only a pattern of fixed positions and
their old values. The top is unchanged. -/
def Matches (u : Ix n → Option X) (g : Tuple n X) :=
  ∀ i y, u i = some y → g i = y

def Positive (S : Syntax N X K r) (R : Rel K r X) (a : X) (d : Diagram K r n)
    (u : Ix n → Option X) (g : Tuple n X) :=
  Holds S R d g a ∧ Matches u g

/-- The second selector is given a left endpoint and a profile. It
selects a complete failed request, including its internally finite width. -/
def Failed (S : Syntax N X K r) (R : Rel K r X) (a : X) (p : Profile K r X)
    (x : X) (d : Diagram K r n) (f : Tuple n X) :=
  S.diagrams n d ∧ Holds S R d f a ∧ Below d f p ∧ ¬ Answer S R d f x

def mask (δ : X) (f : Tuple n X) (i : Ix n) : Option X :=
  if f i < δ then some (f i) else none

/-- Restrict the search to masks that can actually arise from an
internal tuple and an ordinal parameter. An arbitrary external subset
of a nonstandard interval need not have a code. -/
def Masked (S : Syntax N X K r) (u : Ix n → Option X) :=
  ∃ (δ : X) (f : Tuple n X), S.tuples n f ∧ u = mask δ f

theorem mask_eq (h : Matches (mask δ f) g) : Freeze δ f g :=
  fun i l => h i (f i) (if_pos l)

theorem mask_matches (δ : X) (f : Tuple n X) : Matches (mask δ f) f := by
  intro i y he
  unfold mask at he
  split at he
  · exact Option.some.inj he
  · contradiction

theorem failure (h : ¬ Request S R p x a) :
    ∃ m : N, ∃ D : Diagram K r m, ∃ f, Failed S R a p x D f := by
  by_contra none
  apply h
  intro m D ok f holds sub
  by_contra no
  exact none ⟨m,D,f,ok,holds,sub,no⟩

/-- The closure statements concern only fixed-top searches. Their
consequences below δ are proved separately. -/
structure Closed (S : Syntax N X K r) (R : Rel K r X) (a δ : X) : Prop where
  lt : δ < a
  positive : ∀ {n} {d : Diagram K r n} {f}, S.diagrams n d → Holds S R d f a →
    ∃ g, Low g δ ∧ Positive S R a d (mask δ f) g
  negative : ∀ {p x}, x < δ → Fits (ofLex p).2 x → ¬ Request S R p x a →
    ∃ m : N, ∃ D : Diagram K r m, ∃ f, Low f δ ∧ Failed S R a p x D f

def Difference (R : Rel K r X) (a δ : X) (p : Profile K r X) :=
  ∃ x, x < δ ∧ ¬ (R p x δ ↔ R p x a)

def FirstDiff (R : Rel K r X) (a δ : X) :=
  (∃ p, Difference R a δ p) →
    ∃ p, Difference R a δ p ∧ ∀ q, q < p → ¬ Difference R a δ q

theorem Closed.agreement (h : Closed S R a δ) (rows : Rows S R a)
    (first : FirstDiff R a δ) (p : Profile K r X) (x : X) (l : x < δ) :
    R p x δ ↔ R p x a := by
  by_contra no
  obtain ⟨q,⟨y,ly,bad⟩,minimal⟩ := first ⟨p,x,l,no⟩
  have ih (t : Profile K r X) (b : t < q) (z : X) (lz : z < δ) :
      R t z δ ↔ R t z a := by
    by_contra counter
    exact minimal t b ⟨z,lz,counter⟩
  apply bad
  constructor
  · intro low
    obtain ⟨_,fit,req⟩ := (rows δ h.lt.le q y).mp low
    apply (rows a le_rfl q y).mpr
    refine ⟨ly.trans h.lt,fit,?_⟩
    by_contra failed
    obtain ⟨m,D,v,bd,ok,good,sub,absent⟩ := h.negative ly fit failed
    exact absent (req m D ok v ⟨good.code,good.mono,bd,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (bd i)).mpr (good.ends j t i w)⟩ sub)
  · intro top
    obtain ⟨_,fit,req⟩ := (rows a le_rfl q y).mp top
    refine (rows δ h.lt.le q y).mpr ⟨ly,fit,?_⟩
    intro m D ok v good sub
    exact req m D ok v ⟨good.code,good.mono,fun i => (good.low i).trans h.lt,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (good.low i)).mp (good.ends j t i w)⟩ sub

theorem Closed.initial (h : Closed S R a δ) (rows : Rows S R a)
    (first : FirstDiff R a δ) (p : Profile K r X) (fit : Fits (ofLex p).2 δ) :
    R p δ a := by
  refine (rows a le_rfl p δ).mpr ⟨h.lt,fit,?_⟩
  intro m D ok v good _
  obtain ⟨g,bd,w,pin⟩ := h.positive ok good
  exact ⟨g,⟨w.code,w.mono,bd,w.inner,
    fun j t i e => (h.agreement rows first _ _ (bd i)).mpr (w.ends j t i e)⟩,mask_eq pin⟩


/-- Only minima of admitted sets of old ordinals will be needed. -/
structure Separation (X : Type) [LinearOrder X] (a : X) where
  sets : Set (Set X)
  least : ∀ s ∈ sets, (∀ x ∈ s, x < a) → s.Nonempty → ∃ y, IsLeast s y

variable {B : Separation X a}

def SameBefore (p q : Profile K r X) (i : Fin K) :=
  (ofLex p).1 = (ofLex q).1 ∧ ∀ j, j < i → (ofLex p).2 j = (ofLex q).2 j

def project (R : Rel K r X) (a δ : X) (p : Profile K r X) (i : Fin K) : Set X :=
  {z | ∃ q, Difference R a δ q ∧ SameBefore p q i ∧ (ofLex q).2 i = ↑z}

def Admits (B : Separation X a) (R : Rel K r X) (δ : X) :=
  ∀ p i, project R a δ p i ∈ B.sets

theorem Difference.support (rows : Rows S R a) (lt : δ < a)
    (bad : Difference R a δ p) (i : Fin K) (z : X) (eq : (ofLex p).2 i = ↑z) : z < a := by
  obtain ⟨w,l,fail⟩ := bad
  have fit : Fits (ofLex p).2 w := by
    by_cases e : R p w δ
    · exact (rows.shape lt.le e).2
    have e' : R p w a := by
      by_contra f
      exact fail ⟨fun k => (e k).elim,fun k => (f k).elim⟩
    exact (rows.shape le_rfl e').2
  exact (fit.2 i z eq).trans_lt (l.trans lt)

/-- The disagreement index need not be externally well-ordered. Minimize
only its standard many digits, with the marker handled separately. -/
theorem firstDiff (rows : Rows S R a) (lt : δ < a) (adm : Admits B R δ) :
    FirstDiff R a δ := by
  intro non
  let bands := {j : Fin r | ∃ p, Difference R a δ p ∧ (ofLex p).1 = j}
  have ne : bands.Nonempty := by
    obtain ⟨p,h⟩ := non
    exact ⟨_,p,h,rfl⟩
  have pref (m : ℕ) : ∃ p, Difference R a δ p ∧
      (∀ q, Difference R a δ q → ¬ (ofLex q).1 < (ofLex p).1) ∧
      ∀ i : Fin K, i.val < m → ∀ q, Difference R a δ q → SameBefore p q i →
        (ofLex p).2 i ≤ (ofLex q).2 i := by
    induction m with
    | zero =>
      obtain ⟨p,h,b⟩ := (show ∃ p, Difference R a δ p ∧ (ofLex p).1 =
        wellFounded_lt.min bands ne from wellFounded_lt.min_mem bands ne)
      exact ⟨p,h,fun q hq => b.symm ▸ wellFounded_lt.not_lt_min bands
        (show (ofLex q).1 ∈ bands from ⟨q,hq,rfl⟩),fun i bad => (Nat.not_lt_zero i.val bad).elim⟩
    | succ m ih =>
      obtain ⟨p,hp,base,earlier⟩ := ih
      by_cases inside : m < K
      · let i : Fin K := ⟨m,inside⟩
        have pick : ∃ t, Difference R a δ t ∧ SameBefore p t i ∧
            ∀ q, Difference R a δ q → SameBefore p q i → (ofLex t).2 i ≤ (ofLex q).2 i := by
          have small : ∀ z ∈ project R a δ p i, z < a := by
            rintro z ⟨q,hq,_,eq⟩
            exact hq.support rows lt i z eq
          by_cases yes : (project R a δ p i).Nonempty
          · obtain ⟨y,⟨t,ht,same,atY⟩,le⟩ := B.least _ (adm p i) small yes
            refine ⟨t,ht,same,?_⟩
            intro q hq s
            rw [atY]
            cases eq : (ofLex q).2 i with
            | top => exact le_top
            | coe z => exact WithTop.coe_le_coe.mpr (le ⟨q,hq,s,eq⟩)
          · refine ⟨p,hp,⟨rfl,fun _ _ => rfl⟩,?_⟩
            intro q hq s
            cases eq : (ofLex q).2 i with
            | top => exact le_top
            | coe z => exact (yes ⟨z,q,hq,s,eq⟩).elim
        obtain ⟨t,ht,s,low⟩ := pick
        refine ⟨t,ht,fun q hq => by rw [← s.1]; exact base q hq,?_⟩
        intro j lj q hq sq
        have ji : j ≤ i := Nat.le_of_lt_succ lj
        have old : SameBefore p q j := ⟨s.1.trans sq.1,fun u l =>
          (s.2 u (l.trans_le ji)).trans (sq.2 u l)⟩
        rcases ji.eq_or_lt with e|l
        · subst j; exact low q hq old
        · rw [← s.2 j l]
          exact earlier j l q hq old
      · exact ⟨p,hp,base,fun i _ => earlier i (i.isLt.trans_le (le_of_not_gt inside))⟩
  obtain ⟨p,h,base,least⟩ := pref K
  refine ⟨p,h,?_⟩
  intro q l hq
  rcases Prod.Lex.lt_iff.mp l with low|⟨e,i,prev,low⟩
  · exact base q hq low
  · exact (least i i.isLt q hq ⟨e.symm,fun j lj => (prev j lj).symm⟩).not_gt low


/-- Positive and negative search range over internal code carriers
only. No inaccessible tuple of numbers is used to encode a query. -/
abbrev Bundle (N X : Type) [LinearOrder N] (K r : ℕ) :=
  Σ m : N, Diagram K r m × Tuple m X

structure Search (S : Syntax N X K r) (R : Rel K r X) (a : X) where
  pos : ∀ {n : N}, Diagram K r n → (Ix n → Option X) → Tuple n X
  neg : Profile K r X → X → Bundle N X K r
  pos_ok : ∀ {n} (d : Diagram K r n) u, S.diagrams n d → Masked S u →
    (∃ f, Positive S R a d u f) → Positive S R a d u (pos d u)
  neg_ok : ∀ p x, x < a → Fits (ofLex p).2 x →
    (∃ m : N, ∃ d : Diagram K r m, ∃ f, Failed S R a p x d f) →
    Failed S R a p x (neg p x).2.1 (neg p x).2.2

/-- Selector implementations may choose the least accepted codes.
This interface requires minima only for the indicated searches. -/
structure MinSearch (S : Syntax N X K r) (R : Rel K r X) (a : X) where
  posLe : ∀ n : N, Tuple n X → Tuple n X → Prop
  negLe : Bundle N X K r → Bundle N X K r → Prop
  posMin : ∀ {n} (d : Diagram K r n) u, S.diagrams n d → Masked S u →
    (∃ f, Positive S R a d u f) → ∃ g, Positive S R a d u g ∧
      ∀ f, Positive S R a d u f → posLe n g f
  negMin : ∀ p x, x < a → Fits (ofLex p).2 x →
    (∃ m : N, ∃ d : Diagram K r m, ∃ f, Failed S R a p x d f) →
    ∃ b : Bundle N X K r, Failed S R a p x b.2.1 b.2.2 ∧
      ∀ c : Bundle N X K r, Failed S R a p x c.2.1 c.2.2 → negLe b c

/-- Empty searches are transparent. A default bundle is needed only
for the negative search and is never read in the argument. -/
noncomputable def MinSearch.select (m : MinSearch S R a) (zero : X)
    (default : Bundle N X K r) : Search S R a := by
  classical
  refine {
    pos := fun d u =>
      if h : S.diagrams _ d ∧ Masked S u ∧ ∃ f, Positive S R a d u f then
        Classical.choose (m.posMin d u h.1 h.2.1 h.2.2) else fun _ => zero
    neg := fun p x =>
      if h : x < a ∧ Fits (ofLex p).2 x ∧
          ∃ n : N, ∃ d : Diagram K r n, ∃ f, Failed S R a p x d f then
        Classical.choose (m.negMin p x h.1 h.2.1 h.2.2) else default
    pos_ok := ?_
    neg_ok := ?_ }
  · intro n d u ok code ex
    rw [dif_pos (And.intro ok (And.intro code ex))]
    exact (Classical.choose_spec (m.posMin d u ok code ex)).1
  · intro p x l fit ex
    rw [dif_pos (And.intro l (And.intro fit ex))]
    exact (Classical.choose_spec (m.negMin p x l fit ex)).1

def supports (p : Profile K r X) (V : Set X) :=
  ∀ i (y : X), (ofLex p).2 i = ↑y → y ∈ V

def fixed (u : Ix n → Option X) (V : Set X) :=
  ∀ i y, u i = some y → y ∈ V

/-- An internal term-value graph. The positive and negative clauses
state the range consequences of forming a selector term with old
arguments. They mention no prospective cut or changed endpoint. -/
structure Evaluation (s : Search S R a) (γ : X) (t : NoEnum.Values N X) : Prop where
  total : ∀ i, ∃ z, t i z
  single : NoEnum.Single t
  bounded : ∀ i z, t i z → z < a
  seed : ∃ i, t i γ
  down : ∀ i z, t i z → ∀ y, y < z → ∃ j, t j y
  pos : ∀ {n} (d : Diagram K r n) u, S.diagrams n d → Masked S u →
    (∃ f, Positive S R a d u f) → fixed u {z | ∃ i, t i z} →
    ∀ j, ∃ i, t i (s.pos d u j)
  neg : ∀ p x, (∃ i, t i x) → Fits (ofLex p).2 x →
    supports p {z | ∃ i, t i z} →
    (∃ m : N, ∃ d : Diagram K r m, ∃ f, Failed S R a p x d f) →
    ∀ j, ∃ i, t i ((s.neg p x).2.2 j)

variable {s : Search S R a} {γ : X} {t : NoEnum.Values N X}

theorem Evaluation.closure (e : Evaluation s γ t)
    (cut : ∀ z, z < δ ↔ ∃ i, t i z) (lt : δ < a) : Closed S R a δ := by
  refine ⟨lt,?_,?_⟩
  · intro n d f ok h
    have ex : ∃ g, Positive S R a d (mask δ f) g := ⟨f,h,mask_matches δ f⟩
    have mem : fixed (mask δ f) {z | ∃ i, t i z} := by
      intro i y eq
      rw [← mask_matches δ f i y eq]
      apply (cut _).mp
      unfold mask at eq
      split at eq
      · assumption
      · contradiction
    exact ⟨s.pos d (mask δ f),fun j => (cut _).mpr (e.pos d _ ok ⟨δ,f,h.code,rfl⟩ ex mem j),
      s.pos_ok d _ ok ⟨δ,f,h.code,rfl⟩ ex⟩
  · intro p x l fit no
    have sup : supports p {z | ∃ i, t i z} := fun i y eq =>
      (cut y).mp ((fit.2 i y eq).trans_lt l)
    have ex := failure no
    have input := e.neg p x ((cut x).mp l) fit sup ex
    exact ⟨_,_,_,fun j => (cut _).mpr (input j),s.neg_ok p x (l.trans lt) fit ex⟩

def missed (a : X) (t : NoEnum.Values N X) : Set X := {z | z < a ∧ ¬∃ i, t i z}

variable {H : NoEnum.Head X} {outer : Set (NoEnum.Values N X)}

theorem Evaluation.cut (e : Evaluation s γ t)
    (head : ∀ z, z ∈ H.old ↔ z < a)
    (no : NoEnum.NoEnumeration outer H) (listed : t ∈ outer)
    (sep : missed a t ∈ B.sets) :
    ∃ δ, γ < δ ∧ Closed S R a δ := by
  have gap : (missed a t).Nonempty := by
    by_contra full
    refine no ⟨t,listed,e.total,e.single,?_⟩
    intro z
    rw [head]
    constructor
    · intro l
      by_contra miss
      exact full ⟨z,l,miss⟩
    · rintro ⟨i,h⟩
      exact e.bounded i z h
  obtain ⟨δ,⟨lt,absent⟩,min⟩ := B.least _ sep (fun _ h => h.1) gap
  have cut (z) : z < δ ↔ ∃ i, t i z := by
    constructor
    · intro l
      by_contra h
      exact l.not_ge (min (show z ∈ missed a t from ⟨l.trans lt,h⟩))
    · rintro ⟨i,w⟩
      rcases lt_trichotomy z δ with l|eq|l
      · exact l
      · exact (absent ⟨i,eq ▸ w⟩).elim
      · exact (absent (e.down i z w δ l)).elim
  exact ⟨δ,(cut γ).mpr e.seed,e.closure cut lt⟩

/-- The list of codes is provided pointwise. No graph of the sequence
of closure points or of all band prefixes is required. -/
structure Supply (S : Syntax N X K r) (R : Rel K r X) (a : X) where
  rows : Rows S R a
  B : Separation X a
  head : NoEnum.Head X
  old : ∀ z, z ∈ head.old ↔ z < a
  outer : Set (NoEnum.Values N X)
  no : NoEnum.NoEnumeration outer head
  search : Search S R a
  build : ∀ γ, γ < a → ∃ t ∈ outer, Evaluation search γ t ∧ missed a t ∈ B.sets
  fields : ∀ δ, δ < a → Admits B R δ

theorem Supply.cut (A : Supply S R a) (l : γ < a) :
    ∃ δ, γ < δ ∧ Closed S R a δ ∧ FirstDiff R a δ := by
  obtain ⟨t,mem,e,sep⟩ := A.build γ l
  obtain ⟨δ,h,c⟩ := e.cut A.old A.no mem sep
  exact ⟨δ,h,c,firstDiff A.rows c.lt (A.fields δ c.lt)⟩

theorem Supply.initial (A : Supply S R a) (l : γ < a) :
    ∃ u b, γ < u ∧ u < b ∧ b < a ∧ ∀ i : Fin r, R (Price i (high K X)) u b := by
  obtain ⟨u,gu,hu,fu⟩ := A.cut l
  obtain ⟨b,ub,hb,fb⟩ := A.cut hu.lt
  exact ⟨u,b,gu,ub,hb.lt,fun i => (hb.agreement A.rows fb _ _ ub).mpr
    (hu.initial A.rows fu (Price i (high K X)) (high_fits _))⟩


/-- The exact collection of positive demands for an internal input.
Its tabulation is a separation instance on the finite code carrier. -/
def table (R : Rel K r X) (b : X) (p : Profile K r X) (f : Tuple n X) :
    Diagram K r n where
  inner j t u v := R (Price j (value t f)) (f u) (f v)
  ends j t u := Price j (value t f) < p ∧ R (Price j (value t f)) (f u) b

variable {V : ℕ → N → N → Prop} {D : Sentence.Data V} {E : X}

/-- Relate the internal arrays to an enumeration of one old segment.
Only interpretations of the primitive operations are supplied. -/
structure Reading (S : Syntax N X K r) (R : Rel K r X) (D : Sentence.Data V)
    (E : X) where
  e : N ≃ Set.Iic E
  ord : ∀ i j, V 0 i j ↔ (e i).val < (e j).val
  num : ∀ i j, V 2 i j ↔ i < j
  band : Ix D.layers ≃o Fin r
  slot : Fin K ≃o Ix D.arity
  coord : N → WithTop X
  zero : coord D.z = ⊤
  succ : ∀ x, coord (D.S x) = ↑(e x).val
  less : ∀ i j, D.Lt i j ↔ coord i < coord j
  bound : ∀ i j, D.Le i j ↔ coord i = ⊤ ∨ ∃ y : X, coord i = ↑y ∧ y ≤ (e j).val
  zeroKey : ∃ p, D.High p
  tab : ∀ j q x y, D.R j q x y ↔ ∃ h : j < D.layers,
    R (Price (band ⟨j,h⟩) (toLex fun i => coord (D.val q (slot i).val))) (e x).val (e y).val
  tuple : ∀ n v, S.tuples n (fun i => (e (D.val v i.val)).val)
  encode : ∀ n (f : Tuple n X), S.tuples n f → Low f E →
    ∃ v, ∀ i : Ix n, (e (D.val v i.val)).val = f i
  separate : ∀ n (f : Tuple n X), S.tuples n f → StrictMono f →
    ∀ b, b ≤ E → Low f b → ∀ p : Profile K r X, S.diagrams n (table R b p f)

namespace Reading
variable (h : Reading S R D E)

def lab (i : N) := (h.e i).val
def key (q : N) : Key K X := toLex fun i => h.coord (D.val q (h.slot i).val)
def vec (n v : N) : Tuple n X := fun i => h.lab (D.val v i.val)

theorem rel (j q x y : N) : D.R j q x y ↔ ∃ t : j < D.layers,
    R (Price (h.band ⟨j,t⟩) (h.key q)) (h.lab x) (h.lab y) := h.tab j q x y

theorem earlier {q s : N} (l : D.Earlier q s) : h.key q < h.key s := by
  obtain ⟨v,hv,cmp,before⟩ := l
  obtain ⟨i,eq⟩ := h.slot.surjective ⟨v,(h.num _ _).mp hv⟩
  refine ⟨i,?_,?_⟩
  · intro j hj
    have t : (h.slot j).val < v := by
      have b := h.slot.strictMono hj
      rw [eq] at b
      exact b
    exact congrArg h.coord (before _ ((h.num _ _).mpr t))
  · simp only [key,Pi.toLex_apply,eq]
    exact (h.less _ _).mp cmp

theorem equal {q s : N} (same : D.Equal q s) : h.key q = h.key s :=
  funext fun i => congrArg h.coord (same _ ((h.num _ _).mpr (h.slot i).property))

theorem high {q : N} (t : D.High q) : h.key q = PTO.high K X :=
  funext fun i => (congrArg h.coord (t _ ((h.num _ _).mpr (h.slot i).property))).symm.trans h.zero

theorem fits {q x : N} : D.Fits q x ↔ Fits (h.key q) (h.lab x) := by
  constructor
  · intro fit
    constructor
    · intro j i l
      rcases l.eq_or_lt with eq|lt
      · rw [eq]
      exact le_of_not_gt (fun bad => (fit _ ((h.num _ _).mpr (h.slot i).property)).2 _
        ((h.num _ _).mpr (h.slot.strictMono lt)) ((h.less _ _).mpr bad))
    · intro i y eq
      rcases (h.bound _ _).mp (fit _ ((h.num _ _).mpr (h.slot i).property)).1 with top|⟨z,e,le⟩
      · exact (WithTop.coe_ne_top (a := y) (eq.symm.trans top)).elim
      · exact WithTop.coe_injective (e.symm.trans eq) ▸ le
  · intro fit v hv
    obtain ⟨i,eq⟩ := h.slot.surjective ⟨v,(h.num _ _).mp hv⟩
    have keyv : h.key q i = h.coord (D.val q v) := by simp [key,eq]
    constructor
    · apply (h.bound _ _).mpr
      rw [← keyv]
      cases e : h.key q i with
      | top => exact .inl rfl
      | coe y => exact .inr ⟨y,rfl,fit.2 i y e⟩
    · intro w hw cmp
      have wv := (h.num _ _).mp hw
      obtain ⟨j,ej⟩ := h.slot.surjective ⟨w,wv.trans ((h.num _ _).mp hv)⟩
      have ji : j < i := h.slot.lt_iff_lt.mp (by rw [eq,ej]; exact wv)
      have keyw : h.key q j = h.coord (D.val q w) := by simp [key,ej]
      exact (fit.1 ji.le).not_gt (by change h.key q i < h.key q j; rw [keyv,keyw]; exact (h.less _ _).mp cmp)

theorem move {n f g s t : N} (m : D.Move n f g s t) :
    ∃ u : Form K n, h.key s = value u (h.vec n f) ∧ h.key t = value u (h.vec n g) := by
  have each (i : Fin K) : ∃ z : Option (Ix n),
      h.key s i = (match z with | none => ⊤ | some j => ↑(h.vec n f j)) ∧
      h.key t i = (match z with | none => ⊤ | some j => ↑(h.vec n g j)) := by
    rcases m _ ((h.num _ _).mpr (h.slot i).property) with ⟨a,b⟩|⟨j,hj,a,b⟩
    · exact ⟨none,(congrArg h.coord a).symm.trans h.zero,(congrArg h.coord b).symm.trans h.zero⟩
    · exact ⟨some ⟨j,(h.num _ _).mp hj⟩,(congrArg h.coord a).symm.trans (h.succ _),
        (congrArg h.coord b).symm.trans (h.succ _)⟩
  choose u a b using each
  exact ⟨u,funext a,funext b⟩

theorem inc {n f : N} : D.Inc n f ↔ StrictMono (h.vec n f) := by
  constructor
  · exact fun t i j l => (h.ord _ _).mp (t _ _ ((h.num _ _).mpr l)
      ((h.num _ _).mpr j.property))
  · intro t i j l b
    have ij := (h.num _ _).mp l
    have jn := (h.num _ _).mp b
    exact (h.ord _ _).mpr (t (show (⟨i,ij.trans jn⟩ : Ix n) < ⟨j,jn⟩ from ij))

theorem low {n f b : N} : D.Low n f b ↔ Low (h.vec n f) (h.lab b) :=
  ⟨fun hL i => (h.ord _ _).mp (hL _ ((h.num _ _).mpr i.property)),
    fun hL i li => (h.ord _ _).mpr (hL ⟨i,(h.num _ _).mp li⟩)⟩


theorem injective : Function.Injective h.lab :=
  fun _ _ id => h.e.injective (Subtype.ext id)

include h in
theorem reflect (rows : Rows S R a) (lt : E < a) : D.Reflect := by
  intro n c j q b f z cn eq inc low edge
  subst z
  obtain ⟨jb,pay⟩ := (h.rel _ _ _ _).mp edge
  let u : Ix n := ⟨c,(h.num _ _).mp cn⟩
  let v := h.vec n f
  let p := Price (h.band ⟨j,jb⟩) (h.key q)
  have sv := h.inc.mp inc
  have bd := h.low.mp low
  have ok : S.tuples n v := h.tuple n f
  have below : h.lab b ≤ E := (h.e b).property
  let d := table R (h.lab b) p v
  have hd : S.diagrams n d := h.separate n v ok sv _ below bd p
  have input : Holds S R d v (h.lab b) :=
    ⟨ok,sv,bd,fun _ _ _ _ w => w,fun _ _ _ w => w.2⟩
  have less : Below d v p := fun _ _ _ w => w.1
  have req := ((rows _ (below.trans lt.le) p (v u)).mp pay).2.2
  obtain ⟨w,hw,fix⟩ := req n d hd v input less
  obtain ⟨g,gval⟩ := h.encode n w hw.code
    (fun i => (hw.low i).trans_le (h.e (D.val f c)).property)
  have same : h.vec n g = w := funext gval
  subst w
  refine ⟨g,h.inc.mpr hw.mono,?_,h.low.mpr hw.low,?_,?_⟩
  · intro i l
    have ic := (h.num _ _).mp l
    let z : Ix n := ⟨i,ic.trans u.property⟩
    exact h.injective (fix z (sv (show z < u from ic)))
  · intro k s t i l ni nl m prior
    obtain ⟨klt,r⟩ := (h.rel _ _ _ _).mp prior
    obtain ⟨τ,a1,a2⟩ := h.move m
    rw [a1] at r
    apply (h.rel _ _ _ _).mpr
    refine ⟨klt,?_⟩
    rw [a2]
    exact hw.inner _ τ ⟨i,(h.num _ _).mp ni⟩ ⟨l,(h.num _ _).mp nl⟩ r
  · intro k s t i ni m earlier prior
    obtain ⟨klt,r⟩ := (h.rel _ _ _ _).mp prior
    obtain ⟨τ,a1,a2⟩ := h.move m
    rw [a1] at r
    apply (h.rel _ _ _ _).mpr
    refine ⟨klt,?_⟩
    rw [a2]
    apply hw.ends _ τ ⟨i,(h.num _ _).mp ni⟩
    refine ⟨Prod.Lex.lt_iff.mpr ?_,r⟩
    rcases earlier with e|⟨rfl,e⟩
    · exact .inl (h.band.strictMono (show (⟨k,klt⟩ : Ix D.layers) < ⟨j,jb⟩ from
        (h.num _ _).mp e))
    · exact .inr ⟨rfl,a1 ▸ h.earlier e⟩

include h in
theorem laws (rows : Rows S R a) (lt : E < a) (l : x < E)
    (init : ∀ i : Fin r, R (Price i (PTO.high K X)) x E) : D.Laws := by
  refine ⟨?_,?_,?_,?_,?_,?_,h.reflect rows lt⟩
  · intro i e
    exact lt_irrefl _ ((h.ord i i).mp e)
  · intro i j k u v
    exact (h.ord _ _).mpr (((h.ord _ _).mp u).trans ((h.ord _ _).mp v))
  · intro i j
    rcases lt_trichotomy (h.lab i) (h.lab j) with e|e|e
    · exact .inl ((h.ord _ _).mpr e)
    · exact .inr (.inl (h.injective e))
    · exact .inr (.inr ((h.ord _ _).mpr e))
  · obtain ⟨i,hi⟩ := h.e.surjective ⟨x,l.le⟩
    obtain ⟨j,hj⟩ := h.e.surjective ⟨E,le_rfl⟩
    obtain ⟨q,hq⟩ := h.zeroKey
    have ei : h.lab i = x := congrArg Subtype.val hi
    have ej : h.lab j = E := congrArg Subtype.val hj
    refine ⟨i,j,(h.ord _ _).mpr (by rw [hi,hj]; exact l),q,hq,?_⟩
    intro k hk
    apply (h.rel _ _ _ _).mpr
    rw [ei,ej,h.high hq]
    exact ⟨(h.num _ _).mp hk,init _⟩
  · intro j q i k edge
    obtain ⟨v,w⟩ := (h.rel _ _ _ _).mp edge
    have good := rows.shape ((h.e k).property.trans lt.le) w
    exact ⟨(h.num _ _).mpr v,h.fits.mpr good.2,(h.ord _ _).mpr good.1⟩
  · intro j p q i k fit pre edge
    obtain ⟨v,w⟩ := (h.rel _ _ _ _).mp edge
    apply (h.rel _ _ _ _).mpr
    refine ⟨v,rows.weaken ((h.e k).property.trans lt.le) w
      (Prod.Lex.le_iff.mpr (.inr ⟨rfl,?_⟩)) (h.fits.mp fit)⟩
    exact pre.elim (fun l => (h.earlier l).le) (fun e => (h.equal e).le)

end Reading

/-- The complete first-order matrix is verified as soon as the old
row and order codes are available. Neither the table's initial edge
nor its reflection clause occurs among the reading assumptions. -/
theorem Supply.read (A : Supply S R a) (l : γ < a) :
    ∃ E, γ < E ∧ E < a ∧ ∀ {V : ℕ → N → N → Prop} {D : Sentence.Data V},
      Reading S R D E → D.Laws := by
  obtain ⟨u,b,gu,ub,ba,init⟩ := A.initial l
  exact ⟨b,gu.trans ub,ba,fun h => h.laws A.rows ba ub init⟩



open OneY.PairPTO.ACA

/-- Induction for a restricted second-order domain follows from the
one separation instance sending failed codes to their old values. -/
theorem Reading.induct (h : Reading S R D E) (lt : E < a)
    (U : (N → Prop) → Prop)
    (sep : ∀ P, U P → {z | ∃ i, ¬ P i ∧ h.lab i = z} ∈ B.sets) :
    Induct U (V 0) := by
  intro P hP progress i
  by_contra fail
  have small : ∀ z ∈ {z | ∃ i, ¬ P i ∧ h.lab i = z}, z < a := by
    rintro z ⟨j,_,rfl⟩
    exact (h.e j).property.trans_lt lt
  obtain ⟨z,⟨j,no,eq⟩,least⟩ := B.least _ (sep P hP) small ⟨_,i,fail,rfl⟩
  apply no
  apply progress
  intro k less
  by_contra bad
  have earlier : h.lab k < z := ((h.ord k j).mp less).trans_eq eq
  exact earlier.not_ge (least ⟨k,bad,rfl⟩)

section Transfer
open Reduct
variable {U : Type} {W : ℕ → U → U → Prop} [LinearOrder (Num W)]
  {A : Syntax (Num W) X K (r+1)} {T : Rel K (r+1) X}

/-- One sentence in a reduct with arbitrary internal number order.
The input `codes` consists of the two real objects, the primitive
decoding rules, and separation of failed ranks. -/
theorem Supply.codes (supply : Supply A T a) (start : γ < a)
    (codes : ∀ E, γ < E → E < a → ∃ l e : U, RealObj W l ∧ RealObj W e ∧
      ∃ D : Sentence.Data (Sentence.language (Tests W) K (r+1) (Reduct.read W l) (Reduct.read W e)),
      ∃ h : Reading A T D E,
        ∀ P, Reals W P → {z | ∃ i, ¬ P i ∧ h.lab i = z} ∈ supply.B.sets) :
    Codes W K r := by
  obtain ⟨E,gt,lt,go⟩ := supply.read start
  obtain ⟨l,e,ol,oe,D,h,sep⟩ := codes E gt lt
  exact ⟨l,e,ol,oe,fun ρ => (D.real_body ρ).mpr (go h),h.induct lt (Reals W) sep⟩

end Transfer

end OmegaY.PTO.Gap.InternalHull

#print axioms OmegaY.PTO.Gap.InternalHull.firstDiff
#print axioms OmegaY.PTO.Gap.InternalHull.Closed.agreement
#print axioms OmegaY.PTO.Gap.InternalHull.Supply.read
#print axioms OmegaY.PTO.Gap.InternalHull.Supply.codes
