import OneYTruth.Gap.Tarski

/-!
# Checking and assembling level certificates (§9.2)

We construct a semantic test with separate successor and limit clauses.
It inspects only the candidate's rows. The tests for valuations and truth
are local equations; their existence follows from prefix separation and
the specified internal least-failure instances. Representation of the
resulting graphs by objects and correctness of the underlying syntax
coding remain obligations of a concrete model.
-/
namespace OmegaY.PTO.Gap.Certificates

open History Tarski
universe u v
variable {I : Type u} {X F J V N C : Type} [LinearOrder I] [LinearOrder N]

/-- V is the ambient sort of internal finite lists. A list belongs to a
level iff it is empty or is a one-step extension over that level. -/
structure Lists (X V N : Type) [LinearOrder N] where
  length : V → N
  empty : V → Prop
  push : V → X → V → Prop
  grows : ∀ {w x v}, push w x v → length w < length v

namespace Lists
variable (L : Lists X V N)

def legal (d : Set X) (a : Set V) (v : V) : Prop :=
  L.empty v ∨ ∃ w ∈ a, ∃ x ∈ d, L.push w x v

def step (d : Set X) (adm : Set V → Prop) : Depth.Step N V where
  admitted := adm
  rank := L.length
  update := L.legal d
  lower := by
    intro a b v h
    constructor
    · rintro (l | ⟨w,m,x,k,p⟩)
      · exact Or.inl l
      · exact Or.inr ⟨w,(h w (L.grows p)).mp m,x,k,p⟩
    · rintro (l | ⟨w,m,x,k,p⟩)
      · exact Or.inl l
      · exact Or.inr ⟨w,(h w (L.grows p)).mpr m,x,k,p⟩

theorem append {d : Set X} {adm : Set V → Prop} {a : Set V}
    (h : (L.step d adm).Solves a) {w x v} (wIn : w ∈ a) (xIn : x ∈ d)
    (put : L.push w x v) : v ∈ a := (h.2 v).mpr (.inr ⟨w,wIn,x,xIn,put⟩)

end Lists

abbrev Entry (X F V : Type) := History.Row X (Set V) (Set (F × V))
abbrev Rows (I : Type u) (X F V : Type) := Graph I X (Set V) (Set (F × V))
abbrev Codes (C : Type) (I : Type u) (X F V : Type) := Coding C I X (Set V) (Set (F × V))

/-- Admissibility denotes availability at the respective microstages.
No closure is required at arbitrary external domains or assignments. -/
structure Data (I : Type u) (X F J V N : Type) [LinearOrder N] where
  syntaxCode : Syntax F J N
  lists : Lists X V N
  structureAt : I → Set X → Set V → Model F V X J
  domainAt : I → Set X → Prop
  valuesAt : I → Set X → Set V → Prop
  truthAt : I → Set X → Set V → Set (F × V) → Prop
  valClosure : ∀ i d, domainAt i d → Prefix.Closure (lists.step d (valuesAt i d))
  satClosure : ∀ i d a, domainAt i d → (lists.step d (valuesAt i d)).Solves a →
    Prefix.Closure ((structureAt i d a).step syntaxCode (truthAt i d a))
  /-- The membership relation of the ambient term structure. -/
  member : X → X → Prop
  free : F → J
  /-- For each legal formula-valuation pair over a genuine domain,
  a candidate subset with exactly the specified members is representable.
  Its occurrence in the successor row is not assumed. -/
  realize : ∀ i (r : Entry X F V) f v, domainAt i r.domain →
    (lists.step r.domain (valuesAt i r.domain)).Solves r.values →
    ((structureAt i r.domain r.values).step syntaxCode
      (truthAt i r.domain r.values)).Solves r.truth →
    v ∈ r.values → (structureAt i r.domain r.values).valid f v →
    ∃ x, ∀ y, member y x ↔ y ∈ r.domain ∧ ∃ w ∈ r.values,
      (structureAt i r.domain r.values).assign v (free f) y w ∧ (f,w) ∈ r.truth

namespace Data
variable (A : Data I X F J V N)

def params (i : I) (r : Entry X F V) (f : F) (v : V) :=
  v ∈ r.values ∧ (A.structureAt i r.domain r.values).valid f v

def name (i _j : I) (r : Entry X F V) (f : F) (v : V) (x : X) : Prop :=
  ∀ y, A.member y x ↔ y ∈ r.domain ∧ ∃ w ∈ r.values,
    (A.structureAt i r.domain r.values).assign v (A.free f) y w ∧ (f,w) ∈ r.truth

def defined (i j : I) (r : Entry X F V) (x : X) : Prop :=
  ∃ f v, A.params i r f v ∧ A.name i j r f v x

def rules : Rules I X (Set V) (Set (F × V)) where
  valuations i d a := A.domainAt i d ∧ (A.lists.step d (A.valuesAt i d)).Solves a
  satisfaction i d a T := A.domainAt i d ∧ (A.lists.step d (A.valuesAt i d)).Solves a ∧
    ((A.structureAt i d a).step A.syntaxCode (A.truthAt i d a)).Solves T
  val_unique := fun {i d _ _} h l =>
    Depth.Step.unique (Prefix.least (A.valClosure i d h.1)) h.2 l.2
  sat_unique := fun {i d a _ _} h l =>
    Depth.Step.unique (Prefix.least (A.satClosure i d a h.1 h.2.1)) h.2.2 l.2.2
  definable := A.defined

omit [LinearOrder I] in
theorem form {i : I} {d : Set X} (hd : A.domainAt i d) :
    ∃ a T, A.rules.valuations i d a ∧ A.rules.satisfaction i d a T := by
  obtain ⟨a,v,_⟩ := Prefix.existsUnique (A.valClosure i d hd)
  obtain ⟨T,t,_⟩ := Prefix.existsUnique (A.satClosure i d a hd v)
  exact ⟨a,T,⟨hd,v⟩,hd,v,t⟩

/-- Raw local equations. In particular, a terminal row never records an
outgoing edge or contains a chosen future successor. -/
structure Local (i : I) (r : Entry X F V) : Prop where
  dom : A.domainAt i r.domain
  vals : A.valuesAt i r.domain r.values
  sat : A.truthAt i r.domain r.values r.truth
  lists : ∀ v, v ∈ r.values ↔ A.lists.legal r.domain r.values v
  truth : ∀ f v, (f,v) ∈ r.truth ↔
    (A.structureAt i r.domain r.values).valid f v ∧
    (A.structureAt i r.domain r.values).eval r.truth v (A.syntaxCode.node f)

/-- Check the actual contents of each candidate through its own cutoff. -/
structure Check (b : I) (H : Rows I X F V) : Prop where
  scope : ∀ ⦃i r⦄, H i r → i ≤ b
  total : ∀ i, i ≤ b → ∃ r, H i r
  unique : ∀ ⦃i r s⦄, H i r → H i s → r = s
  localRow : ∀ ⦃i r⦄, H i r → A.Local i r
  limit : ∀ ⦃i r⦄, H i r → (¬ ∃ j, Next j i) → ∀ x,
    x ∈ r.domain ↔ ∃ j, j < i ∧ ∃ s, H j s ∧ x ∈ s.domain
  sound : ∀ ⦃i j r s⦄, Next j i → H j s → H i r → ∀ x ∈ r.domain, A.defined j i s x
  complete : ∀ ⦃i j r s⦄, Next j i → H j s → H i r →
    ∀ f v, A.params j s f v → ∀ x, A.name j i s f v x → x ∈ r.domain

theorem check_iff {b : I} {H : Rows I X F V} :
    A.Check b H ↔ Pass A.rules (fun i => i ≤ b) H := by
  constructor
  · intro chk
    refine ⟨fun _ _ l h => l.le.trans h,chk.scope,fun {i} => chk.total i,chk.unique,?_⟩
    intro i r ir
    have row := chk.localRow ir
    have vs : (A.lists.step r.domain (A.valuesAt i r.domain)).Solves r.values :=
      ⟨row.vals,row.lists⟩
    refine ⟨?_,⟨row.dom,vs⟩,row.dom,vs,row.sat,fun p => row.truth p.1 p.2⟩
    intro x
    constructor
    · intro m
      by_cases e : ∃ j, Next j i
      · obtain ⟨j,n⟩ := e
        obtain ⟨s,js⟩ := chk.total j (n.1.le.trans (chk.scope ir))
        exact Or.inl ⟨j,n,s,js,chk.sound n js ir x m⟩
      · exact Or.inr ⟨e,(chk.limit ir e x).mp m⟩
    · rintro (⟨j,n,s,js,f,v,h,p⟩ | ⟨e,w⟩)
      · exact chk.complete n js ir f v h x p
      · exact (chk.limit ir e x).mpr w
  · intro p
    refine ⟨p.inside,fun _ h => p.cover h,p.single,?_,?_,?_,?_⟩
    · intro i r ir
      obtain ⟨_,⟨d,v⟩,_,_,t⟩ := p.valid ir
      exact ⟨d,v.1,t.1,v.2,fun f w => t.2 (f,w)⟩
    · intro i r h n
      exact p.limit n h
    · intro i j r s n js ir x m
      exact (p.successor n js ir x).mp m
    · intro i j r s n js ir f v h x m
      exact (p.successor n js ir x).mpr ⟨f,v,h,m⟩

theorem def_inclusion {b : I} {H : Rows I X F V} (c : A.Check b H)
    {i j : I} {r s : Entry X F V} (adj : Next j i) (prev : H j s) (now : H i r)
    (f : F) (v : V) (ok : A.params j s f v) : ∃ x ∈ r.domain, A.name j i s f v x := by
  have sat := ((A.check_iff.mp c).valid prev).2.2
  obtain ⟨x,h⟩ := A.realize j s f v sat.1 sat.2.1 sat.2.2 ok.1 ok.2
  exact ⟨x,c.complete adj prev now f v ok x h,h⟩

/-- A history object has a last index and a graph. The construction below
only needs graph formation by a bounded scan, forming the next domain,
and adding one available record. No history object is assumed initially. -/
structure Store (D : Codes C I X F V) where
  pool : I → Set C
  budget : I → Set C
  nested : ∀ {i j}, i < j → budget i ⊆ pool j
  available : I → Rows I X F V → Prop
  collect : ∀ i, available i (D.scan (pool i) i (fun c => A.Check (D.last c) (D.read c)))
  domain : ∀ i H, available i H → Pass A.rules (fun j => j < i) H →
    A.domainAt i {x | A.rules.member H i x}
  pair : ∀ i H r, available i H → A.Local i r →
    ∃ c ∈ budget i, D.last c = i ∧ D.read c = put H i r
  least : ∀ i, ∀ c ∈ pool i, D.last c < i → A.Check (D.last c) (D.read c) →
    ∀ d ∈ pool i, D.last d < i → A.Check (D.last d) (D.read d) →
      FirstDiff (D.read c) (D.read d)

namespace Store

variable {A} {D : Codes C I X F V} (W : A.Store D)

def search : Search A.rules D where
  pool := W.pool
  budget := W.budget
  test _ c := A.Check (D.last c) (D.read c)
  old := W.nested
  absolute _ _ _ _ := A.check_iff
  least := W.least
  form i H e h := A.form (W.domain i H (e.symm ▸ W.collect i) h)
  pack i r h :=
    W.pair i _ r (W.collect i) (((A.check_iff).mpr h).localRow
      (i:=i) (r:=r) (.inr ⟨rfl,rfl⟩))

def supplied (i : I) : Prop :=
  ∃ c ∈ W.budget i, D.last c = i ∧ A.Check i (D.read c)

theorem supplied_iff (i : I) : W.supplied i ↔ W.search.present i := by
  unfold supplied Search.present
  simp only [search,A.check_iff]

/-- A single definable minimum principle suffices for the assembly step. -/
def FirstFailure : Prop :=
  (∃ i, ¬ W.supplied i) → ∃ i, ¬ W.supplied i ∧ ∀ j, j < i → W.supplied j

theorem all (min : W.FirstFailure) : ∀ i, W.supplied i := by
  intro i
  apply (W.supplied_iff i).mpr
  apply W.search.coverage
  unfold FirstFailure at min
  simp only [W.supplied_iff] at min
  exact min

/-- The label sort B may be a nonstandard number sort. Each label gets
a code at its own budget, without any internal choice of a family of codes. -/
theorem certified {B : Type} {L : Type v} [LinearOrder L] (min : W.FirstFailure)
    (cut : B → I) (birth : C → L) (bound : B → L) (ceiling : L)
    (placed : ∀ n, ∀ c ∈ W.budget (cut n), birth c < bound n)
    (small : ∀ n, bound n < ceiling) :
    ∀ n, ∃ c, birth c < ceiling ∧ D.last c = cut n ∧ A.Check (cut n) (D.read c) := by
  intro n
  obtain ⟨c,m,e,h⟩ := W.all min (cut n)
  exact ⟨c,(placed n c m).trans (small n),e,h⟩

end Store
end Data

open Ordinal OneYTruth.Gap.Clock
open scoped Ordinal

abbrev Cut (a : Ordinal.{0}) (k : ℕ) := {i : Ordinal.{0} // i < a ^ k * ω}

def target {a : Ordinal.{0}} (h : Head a) (k n : ℕ) : Cut a k :=
  ⟨a ^ k * ((4 * n + 40 : ℕ) : Ordinal), h.height_lt _⟩

/-- External ordinal check at the precise block height. All quantification
over internal labels was handled by Store.certified. The ordinal arithmetic
here uses standard integers and the given head-closure conditions. -/
theorem standard_budget {a : Ordinal.{0}} (h : Head a) {k : ℕ} (pos : 0 < k)
    {A : Data (Cut a k) X F J V N} {D : Codes C (Cut a k) X F V}
    (W : A.Store D) (min : W.FirstFailure) (birth : C → Ordinal.{0})
    (placed : ∀ i, ∀ c ∈ W.budget i, birth c < ω ^ (2 : ℕ) * (i.val+1)) :
    ∀ n : ℕ, let γ := target h k n;
      (∃ c, birth c < a ^ k * ω ∧ D.last c = γ ∧ A.Check γ (D.read c)) ∧
      (∀ i : Ordinal, i < (a+1)^k * ((n+1 : ℕ) : Ordinal) → a + ω + ω * i + ω < γ.val) := by
  intro n
  exact ⟨W.certified min (target h k) birth
    (fun m => ω ^ (2 : ℕ) * ((target h k m).val + 1))
    (a ^ k * ω) (fun m => placed _) (h.history_lt pos) n,fun _ => h.clock_lt pos n⟩

#print axioms Data.check_iff
#print axioms Data.form
#print axioms Data.def_inclusion
#print axioms Data.Store.certified
#print axioms standard_budget
end OmegaY.PTO.Gap.Certificates
