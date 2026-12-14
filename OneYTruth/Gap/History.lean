import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic

/-!
# Checked prefixes of a level history

This is the semantic part of the compatible-union argument in §9.2. The
index order need not be externally well-founded. Minimal disagreement is
required **only** for two accepted codes. The last row is a complete row
in its own right. A successor test reads the previous row and the next
domain, so an optional witness of this test never changes an older row.

All quantifier sorts below stand for given carriers. This file does not
yet construct an object-language formula, prove its absoluteness, or prove
that any particular level contains the required codes. In particular the
coverage condition refers to prefixes in the given pool, not arbitrary
external solutions.
-/

namespace OmegaY.PTO.Gap.History

universe u v w z q

variable {I : Type u} {X : Type v} {V : Type w} {S : Type z} {C : Type q}

/-- Only canonical data. Auxiliary witnesses are allowed in the code type. -/
structure Row (X : Type v) (V : Type w) (S : Type z) where
  domain : Set X
  values : V
  truth : S

abbrev Graph (I : Type u) (X : Type v) (V : Type w) (S : Type z) :=
  I → Row X V S → Prop

/-- Instantiation must prove uniqueness of a valuation domain and a truth
table using the appropriate internal length and depth inductions. -/
structure Rules (I : Type u) (X : Type v) (V : Type w) (S : Type z) where
  valuations : I → Set X → V → Prop
  satisfaction : I → Set X → V → S → Prop
  val_unique : ∀ {i d a b}, valuations i d a → valuations i d b → a = b
  sat_unique : ∀ {i d a p q}, satisfaction i d a p → satisfaction i d a q → p = q
  definable : I → I → Row X V S → X → Prop

variable [LinearOrder I]

/-- The adjacent-stage test only needs the interval between the two points. -/
def Next (i j : I) : Prop := i < j ∧ ∀ b, b < j → b ≤ i

theorem Next.unique {i j k : I} (a : Next i k) (b : Next j k) : i = j :=
  le_antisymm (b.2 _ a.1) (a.2 _ b.1)

variable {F : Rules I X V S} {A B : I → Prop} {H K : Graph I X V S}
  {i j : I} {r s : Row X V S}

/-- A successor takes precisely the definable subsets, a limit takes the
union of the earlier domains, and the empty union handles the first point. -/
def Rules.member (F : Rules I X V S) (H : Graph I X V S) (i : I) (x : X) : Prop :=
  (∃ j, Next j i ∧ ∃ r, H j r ∧ F.definable j i r x) ∨
  ((¬ ∃ j, Next j i) ∧ ∃ j, j < i ∧ ∃ r, H j r ∧ x ∈ r.domain)

def Rules.check (F : Rules I X V S) (H : Graph I X V S) (i : I) (r : Row X V S) : Prop :=
  (∀ x, x ∈ r.domain ↔ F.member H i x) ∧
  F.valuations i r.domain r.values ∧ F.satisfaction i r.domain r.values r.truth

/-- A single row is checked even if it happens to be the last row. -/
structure Pass (F : Rules I X V S) (A : I → Prop) (H : Graph I X V S) : Prop where
  initial : ∀ ⦃i j⦄, j < i → A i → A j
  inside : ∀ ⦃i r⦄, H i r → A i
  cover : ∀ ⦃i⦄, A i → ∃ r, H i r
  single : ∀ ⦃i r s⦄, H i r → H i s → r = s
  valid : ∀ ⦃i r⦄, H i r → F.check H i r

theorem Pass.successor (h : Pass F A H) (n : Next j i)
    (old : H j s) (now : H i r) (x : X) :
    x ∈ r.domain ↔ F.definable j i s x := by
  rw [(h.valid now).1 x]
  constructor
  · rintro (⟨k, nk, t, ht, e⟩ | ⟨l, _⟩)
    · obtain rfl := n.unique nk
      obtain rfl := h.single old ht
      exact e
    · exact (l ⟨j,n⟩).elim
  · exact fun e => .inl ⟨j,n,s,old,e⟩

theorem Pass.limit (h : Pass F A H) (n : ¬ ∃ j, Next j i) (now : H i r) (x : X) :
    x ∈ r.domain ↔ ∃ j, j < i ∧ ∃ s, H j s ∧ x ∈ s.domain := by
  rw [(h.valid now).1 x]
  constructor
  · rintro (⟨j,hj,_⟩ | ⟨_,e⟩)
    · exact (n ⟨j,hj⟩).elim
    · exact e
  · exact fun e => .inr ⟨n,e⟩

theorem Pass.first (h : Pass F A H) (n : ∀ j, ¬ j < i) (now : H i r) :
    r.domain = ∅ := by
  have l : ¬ ∃ j, Next j i := fun ⟨j,e⟩ => n j e.1
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨j,hj,_⟩ := (h.limit l now x).mp hx
  exact n j hj

def Below (H K : Graph I X V S) (i : I) : Prop :=
  ∀ j, j < i → ∀ r, H j r ↔ K j r

theorem Below.symm (e : Below H K i) : Below K H i :=
  fun j l r => (e j l r).symm

theorem Below.member (e : Below H K i) (F : Rules I X V S) (x : X) :
    F.member H i x ↔ F.member K i x := by
  have go : ∀ {P Q : Graph I X V S}, Below P Q i → F.member P i x → F.member Q i x := by
    rintro P Q b (⟨j,n,r,h,d⟩ | ⟨n,j,l,r,h,d⟩)
    · exact .inl ⟨j,n,r,(b j n.1 r).mp h,d⟩
    · exact .inr ⟨n,j,l,r,(b j l r).mp h,d⟩
  exact ⟨go e,go e.symm⟩

theorem Below.check (e : Below H K i) (h : F.check H i r) : F.check K i r :=
  ⟨fun x => (h.1 x).trans (e.member F x),h.2⟩

/-- No information from the rows after the cut is used. -/
theorem Below.unique (e : Below H K i) (h : F.check H i r) (k : F.check K i s) :
    r = s := by
  have h' := e.check h
  have same : r.domain = s.domain :=
    Set.ext fun x => (h'.1 x).trans (k.1 x).symm
  rcases r with ⟨d,a,t⟩
  rcases s with ⟨d',a',t'⟩
  change d = d' at same
  subst d'
  obtain rfl := F.val_unique h'.2.1 k.2.1
  obtain rfl := F.sat_unique h'.2.2 k.2.2
  rfl

def Diff (H K : Graph I X V S) (i : I) : Prop :=
  ∃ r s, H i r ∧ K i s ∧ r ≠ s

/-- An internal least-counterexample instance restricted to this pair of
graphs. No external IsWellOrder or WellFoundedLT instance is assumed. -/
def FirstDiff (H K : Graph I X V S) : Prop :=
  (∃ i, Diff H K i) → ∃ i, Diff H K i ∧ ∀ j, j < i → ¬ Diff H K j

theorem Pass.compatible (h : Pass F A H) (k : Pass F B K) (l : FirstDiff H K)
    (hr : H i r) (ks : K i s) : r = s := by
  by_contra bad
  obtain ⟨d,⟨a,b,ha,hb,ne⟩,minimal⟩ := l ⟨i,r,s,hr,ks,bad⟩
  have e : Below H K d := by
    intro j jd t
    constructor
    · intro ht
      obtain ⟨v,hv⟩ := k.cover (k.initial jd (k.inside hb))
      have eq : t = v := by
        by_contra nt
        exact minimal j jd ⟨t,v,ht,hv,nt⟩
      exact eq.symm ▸ hv
    · intro kt
      obtain ⟨v,hv⟩ := h.cover (h.initial jd (h.inside ha))
      have eq : v = t := by
        by_contra nt
        exact minimal j jd ⟨v,t,hv,kt,nt⟩
      exact eq ▸ hv
  exact ne (e.unique (h.valid ha) (k.valid hb))

/-- A history coding does not have to be injective. In particular, the code
can carry proofs or search witnesses that are not part of the principal rows. -/
structure Coding (C : Type q) (I : Type u) (X : Type v) (V : Type w) (S : Type z) where
  last : C → I
  read : C → Graph I X V S

namespace Coding

variable (D : Coding C I X V S) (F : Rules I X V S) (pool : Set C) (γ : I)

/-- Only candidates in the supplied pool ending strictly before γ. -/
def Accepted (c : C) : Prop :=
  c ∈ pool ∧ D.last c < γ ∧ Pass F (fun i => i ≤ D.last c) (D.read c)

/-- Union by principal record, with one search over the given pool. -/
def join : Graph I X V S :=
  fun i r => ∃ c, D.Accepted F pool γ c ∧ D.read c i r

def Supply : Prop :=
  ∀ i, i < γ → ∃ c, D.Accepted F pool γ c ∧ i ≤ D.last c

def LocalMin : Prop :=
  ∀ c d, D.Accepted F pool γ c → D.Accepted F pool γ d → FirstDiff (D.read c) (D.read d)

variable {D F pool γ} {c : C}

theorem Accepted.pass (h : D.Accepted F pool γ c) :
    Pass F (fun i => i ≤ D.last c) (D.read c) := h.2.2

theorem Accepted.into (h : D.Accepted F pool γ c) (hr : D.read c i r) :
    D.join F pool γ i r := ⟨c,h,hr⟩

theorem join_inside (p : D.join F pool γ i r) : i < γ := by
  obtain ⟨_,h,t⟩ := p
  exact lt_of_le_of_lt (h.pass.inside t) h.2.1

theorem join_single (l : D.LocalMin F pool γ)
    (p : D.join F pool γ i r) (q : D.join F pool γ i s) : r = s := by
  obtain ⟨c,h,hr⟩ := p
  obtain ⟨d,k,ks⟩ := q
  exact h.pass.compatible k.pass (l c d h k) hr ks

/-- The union agrees with every accepted candidate on its whole domain. -/
theorem Accepted.agrees (h : D.Accepted F pool γ c) (l : D.LocalMin F pool γ)
    (hi : i ≤ D.last c) : D.read c i r ↔ D.join F pool γ i r := by
  refine ⟨h.into, fun hr => ?_⟩
  obtain ⟨t,ht⟩ := h.pass.cover hi
  have eq := join_single l (h.into ht) hr
  exact eq ▸ ht

theorem join_covers_iff :
    (∀ i, i < γ → ∃ r, D.join F pool γ i r) ↔ D.Supply F pool γ := by
  constructor
  · intro h j hj
    obtain ⟨_,c,k,t⟩ := h j hj
    exact ⟨c,k,k.pass.inside t⟩
  · intro h j hj
    obtain ⟨c,k,l⟩ := h j hj
    obtain ⟨r,hr⟩ := k.pass.cover l
    exact ⟨r,k.into hr⟩

/-- Candidate correctness is local to older rows. In particular, coverage
of a cofinal family suffices, without any sequence selecting candidates. -/
theorem join_pass (l : D.LocalMin F pool γ) (supply : D.Supply F pool γ) :
    Pass F (fun i => i < γ) (D.join F pool γ) where
  initial _ _ v w := lt_trans v w
  inside := fun {_ _} => join_inside
  cover := fun {i} => join_covers_iff.mpr supply i
  single := fun {_ _ _} => join_single l
  valid := by
    rintro i r ⟨c,h,p⟩
    have b : Below (D.read c) (D.join F pool γ) i := by
      intro j hj t
      exact h.agrees l (le_trans hj.le (h.pass.inside p))
    exact b.check (h.pass.valid p)

/-- Exact ending at each earlier point is a convenient sufficient condition
when using the strict budget for a preceding stage. -/
theorem supply_of_exact (e : ∀ i, i < γ → ∃ c ∈ pool, D.last c = i ∧
    Pass F (fun j => j ≤ i) (D.read c)) : D.Supply F pool γ := by
  intro i hi
  obtain ⟨c,pc,rfl,hp⟩ := e i hi
  exact ⟨c,⟨pc,hi,hp⟩,le_rfl⟩

end Coding

/-- Extending a history by a new top row does not change old records. -/
def put (H : Graph I X V S) (γ : I) (t : Row X V S) : Graph I X V S :=
  fun j r => H j r ∨ (j = γ ∧ r = t)

variable {γ : I} {t : Row X V S}

theorem put_below (p : i ≤ γ) : Below H (put H γ t) i := by
  intro j l r
  refine ⟨Or.inl, ?_⟩
  rintro (h | ⟨e,_⟩)
  · exact h
  · exact ((lt_of_lt_of_le l p).ne e).elim

theorem Pass.append (h : Pass F (fun i => i < γ) H) (e : F.check H γ t) :
    Pass F (fun i => i ≤ γ) (put H γ t) where
  initial _ _ l u := le_trans l.le u
  inside := by
    rintro i r (hr | ⟨eq,_⟩)
    · exact (h.inside hr).le
    · exact eq.le
  cover := by
    intro j hj
    rcases lt_or_eq_of_le hj with l | eq
    · obtain ⟨v,p⟩ := h.cover l
      exact ⟨v,Or.inl p⟩
    · exact ⟨t,.inr ⟨eq,rfl⟩⟩
  single := by
    rintro i r s (hr | ⟨eq,er⟩) (hs | ⟨eq',es⟩)
    · exact h.single hr hs
    · exact ((h.inside hr).ne eq').elim
    · exact ((h.inside hs).ne eq).elim
    · exact er.trans es.symm
  valid := by
    rintro i r (hr | ⟨rfl,rfl⟩)
    · exact (put_below (h.inside hr).le).check (h.valid hr)
    · exact (put_below le_rfl).check e

/-- If the layer provides a valuation domain and a satisfaction table at
the next domain, extend the checked union. `D` can forget all witnesses
to the old successor clauses. No global collection hypothesis occurs. -/
theorem Coding.join_extend {D : Coding C I X V S} {pool : Set C}
    (l : D.LocalMin F pool γ) (supply : D.Supply F pool γ)
    (next : ∃ v t, F.valuations γ {x | F.member (D.join F pool γ) γ x} v ∧
      F.satisfaction γ {x | F.member (D.join F pool γ) γ x} v t) :
    ∃ r, Pass F (fun j => j ≤ γ) (put (D.join F pool γ) γ r) := by
  obtain ⟨v,t,hv,ht⟩ := next
  exact ⟨⟨_,v,t⟩,(Coding.join_pass l supply).append ⟨fun _ => Iff.rfl,hv,ht⟩⟩

/-! A layer reads only its own codes. If their row checks and all external
row checks coincide on those codes, then the two history searches agree,
even if no choice of an accepted code is available as an internal function. -/

/-- The actual search, allowing the predicate checked in a layer to
be written independently of the semantics of Pass. -/
def Coding.scan (D : Coding C I X V S) (pool : Set C) (γ : I) (ok : C → Prop) :
    Graph I X V S :=
  fun j r => ∃ c ∈ pool, D.last c < γ ∧ ok c ∧ D.read c j r

theorem Coding.scan_iff {D : Coding C I X V S} {pool : Set C} {ok : C → Prop}
    (abs : ∀ c ∈ pool, D.last c < γ →
      (ok c ↔ Pass F (fun j => j ≤ D.last c) (D.read c))) :
    D.scan pool γ ok i r ↔ D.join F pool γ i r := by
  constructor
  · rintro ⟨c,p,l,o,u⟩
    exact ⟨c,⟨p,l,(abs c p l).mp o⟩,u⟩
  · rintro ⟨c,⟨p,l,o⟩,u⟩
    exact ⟨c,p,l,(abs c p l).mpr o,u⟩

/-- Increasing a pool of certificates does not change the union once the
smaller pool covers the requested segment. No equality of codes is needed. -/
theorem Coding.join_stable {D : Coding C I X V S} {small large : Set C}
    (sub : small ⊆ large) (l : D.LocalMin F large γ) (supply : D.Supply F small γ) :
    D.join F small γ i r ↔ D.join F large γ i r := by
  have lift : ∀ {j t}, D.join F small γ j t → D.join F large γ j t := by
    rintro j t ⟨c,⟨p,h,b⟩,u⟩
    exact ⟨c,⟨sub p,h,b⟩,u⟩
  refine ⟨lift,fun h => ?_⟩
  obtain ⟨t,u⟩ := join_covers_iff.mpr supply i (join_inside h)
  exact (join_single l (lift u) h) ▸ u

/-! One way to provide the two uniqueness clauses in Rules. The length
or depth order may be nonstandard. The local recursion is allowed to read
all earlier truth values, including negative queries. -/

namespace Depth

variable {D : Type*} [LinearOrder D] {P : Type*}

/-- An address may stand for a tuple or for a formula-assignment pair.
The update at that address is extensional in the lower part of its input. -/
structure Step (D : Type*) [LinearOrder D] (P : Type*) where
  /-- E.g. the tables represented by objects in the background model.
  This avoids requiring induction on arbitrary external predicates. -/
  admitted : Set P → Prop
  rank : P → D
  update : Set P → P → Prop
  lower : ∀ {a b : Set P} {p : P},
    (∀ q, rank q < rank p → (q ∈ a ↔ q ∈ b)) → (update a p ↔ update b p)

def Step.Solves (g : Step D P) (a : Set P) : Prop :=
  g.admitted a ∧ ∀ p, p ∈ a ↔ g.update a p

def Disagrees (a b : Set P) (p : P) : Prop :=
  ¬ (p ∈ a ↔ p ∈ b)

/-- An internal instance of least disagreement, only for solutions. -/
def Step.Least (g : Step D P) : Prop :=
  ∀ a b, g.Solves a → g.Solves b → (∃ p, Disagrees a b p) →
    ∃ p, Disagrees a b p ∧ ∀ q, g.rank q < g.rank p → ¬ Disagrees a b q

theorem Step.unique {g : Step D P} {a b : Set P}
    (m : g.Least) (ha : g.Solves a) (hb : g.Solves b) : a = b := by
  apply Set.ext
  intro p
  by_contra ne
  obtain ⟨w,bad,prev⟩ := m a b ha hb ⟨p,ne⟩
  have earlier : ∀ q, g.rank q < g.rank w → (q ∈ a ↔ q ∈ b) :=
    fun q l => Classical.byContradiction (prev q l)
  exact bad ((ha.2 w).trans ((g.lower earlier).trans (hb.2 w).symm))

/-- Package two depth recursions. The second uses the first solution,
so the uniqueness proof never needs to compare two different domains. -/
def rules {Q : Type*} (val : I → Set X → Step D P)
    (sat : I → Set X → Set P → Step D Q)
    (vmin : ∀ i d, (val i d).Least) (smin : ∀ i d v, (sat i d v).Least)
    (definable : I → I → Row X (Set P) (Set Q) → X → Prop) :
    Rules I X (Set P) (Set Q) where
  valuations i d := (val i d).Solves
  satisfaction i d v := (sat i d v).Solves
  val_unique := fun {i d _ _} => Step.unique (vmin i d)
  sat_unique := fun {i d v _ _} => Step.unique (smin i d v)
  definable := definable

end Depth

/-- A one-step construction, expressed entirely in terms of the layer
search. An internal proof still needs to define the search, to establish
the indicated absoluteness and existence properties, and to re-encode
the resulting graph at the next layer. -/
theorem Coding.scan_extend {D : Coding C I X V S} {pool : Set C} {ok : C → Prop}
    (abs : ∀ c ∈ pool, D.last c < γ →
      (ok c ↔ Pass F (fun j => j ≤ D.last c) (D.read c)))
    (min : ∀ c ∈ pool, D.last c < γ → ok c →
      ∀ d ∈ pool, D.last d < γ → ok d → FirstDiff (D.read c) (D.read d))
    (exists_old : ∀ j, j < γ → ∃ c ∈ pool, D.last c = j ∧ ok c)
    (next : ∃ v t, F.valuations γ {x | F.member (D.scan pool γ ok) γ x} v ∧
      F.satisfaction γ {x | F.member (D.scan pool γ ok) γ x} v t) :
    ∃ r, Pass F (fun j => j ≤ γ) (put (D.scan pool γ ok) γ r) := by
  have eq : D.scan pool γ ok = D.join F pool γ := by
    funext j r
    exact propext (Coding.scan_iff abs)
  have l : D.LocalMin F pool γ := by
    rintro c d ⟨pc,hc,kc⟩ ⟨pd,hd,kd⟩
    exact min c pc hc ((abs c pc hc).mpr kc) d pd hd ((abs d pd hd).mpr kd)
  have supply : D.Supply F pool γ := by
    apply Coding.supply_of_exact
    intro j hj
    obtain ⟨c,p,rfl,o⟩ := exists_old j hj
    exact ⟨c,p,rfl,(abs c p hj).mp o⟩
  rw [eq] at next ⊢
  exact Coding.join_extend l supply next

end OmegaY.PTO.Gap.History

#print axioms OmegaY.PTO.Gap.History.Pass.compatible
#print axioms OmegaY.PTO.Gap.History.Coding.join_pass
#print axioms OmegaY.PTO.Gap.History.Coding.join_extend
#print axioms OmegaY.PTO.Gap.History.Coding.join_stable
#print axioms OmegaY.PTO.Gap.History.Coding.scan_iff
#print axioms OmegaY.PTO.Gap.History.Depth.Step.unique
#print axioms OmegaY.PTO.Gap.History.Coding.scan_extend
