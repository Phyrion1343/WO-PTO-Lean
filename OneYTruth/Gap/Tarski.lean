import OneYTruth.Gap.Refine

/-!
# Internal syntax depth, satisfaction, and compatible unions (§§9.1–9.2)

The type of formula codes and the depth order can both be nonstandard.
A view describes just one node. No induction over an external parse tree
and no well-foundedness instance for the depth order is used.
-/
namespace OmegaY.PTO.Gap.Tarski

open History
variable {F V X J D : Type} [LinearOrder D]

/-- One layer of syntax. A variable index is a member of the internal
index sort. Malformed syntax gets a false value. -/
inductive View (F J : Type)
  | bad
  | equal (i j : J)
  | member (i j : J)
  | neg (p : F)
  | conj (p q : F)
  | ex (i : J) (p : F)

def View.earlier (d : D) (depth : F → D) : View F J → Prop
  | .neg p | .ex _ p => depth p < d
  | .conj p q => depth p < d ∧ depth q < d
  | _ => True

structure Syntax (F J D : Type) [LinearOrder D] where
  node : F → View F J
  depth : F → D
  smaller : ∀ f, (node f).earlier (depth f) depth

/-- X consists of representatives in a fixed level, V of available
internal valuations. Partial lookup allows an empty level. Substitution
is a relation, so even a noncanonical representation is allowed. -/
structure Model (F V X J : Type) where
  valid : F → V → Prop
  read : V → J → X → Prop
  assign : V → J → X → V → Prop
  exists_update : ∀ v i a, ∃ w, assign v i a w
  same : X → X → Prop
  mem : X → X → Prop
  eqv : Equivalence same
  respects : ∀ {a b c d}, same a c → same b d → (mem a b ↔ mem c d)

namespace Model
variable (M : Model F V X J)

def atom (rel : X → X → Prop) (v : V) (i j : J) :=
  ∃ x y, M.read v i x ∧ M.read v j y ∧ rel x y

def eval (T : Set (F × V)) (v : V) : View F J → Prop
  | .bad => False
  | .equal i j => M.atom M.same v i j
  | .member i j => M.atom M.mem v i j
  | .neg p => (p,v) ∉ T
  | .conj p q => (p,v) ∈ T ∧ (q,v) ∈ T
  | .ex i p => ∃ x w, M.assign v i x w ∧ (p,w) ∈ T

theorem local_eval {s : Syntax F J D} {A B : Set (F × V)} {d : D} (v : V)
    (prev : ∀ q : F × V, s.depth q.1 < d → (q ∈ A ↔ q ∈ B))
    (c : View F J) (small : c.earlier d s.depth) : M.eval A v c ↔ M.eval B v c := by
  cases c with
  | bad | equal | member => exact Iff.rfl
  | neg p => exact not_congr (prev (p,v) small)
  | conj p q => exact and_congr (prev (p,v) small.1) (prev (q,v) small.2)
  | ex i p =>
    exact exists_congr fun _ => exists_congr fun w => and_congr_right' (prev (p,w) small)

def step (s : Syntax F J D) (admitTable : Set (F × V) → Prop) :
    Depth.Step D (F × V) where
  admitted := admitTable
  rank a := s.depth a.1
  update T a := M.valid a.1 a.2 ∧ M.eval T a.2 (s.node a.1)
  lower := fun {_A _B p} h => and_congr_right' (M.local_eval (s:=s) p.2 h _ (s.smaller p.1))

/-- The equivalence of valuations need only hold for the permitted
valuations. There is no chosen infinite list of their representatives. -/
structure Transport (E : V → V → Prop) : Prop where
  symm : ∀ {v w}, E v w → E w v
  valid : ∀ {v w}, E v w → ∀ f, M.valid f v → M.valid f w
  read : ∀ {v w}, E v w → ∀ i x, M.read v i x → ∃ y, M.read w i y ∧ M.same x y
  change : ∀ {v w}, E v w → ∀ i x y v', M.same x y →
    M.assign v i x v' → ∃ w', M.assign w i y w' ∧ E v' w'

variable {M} {E : V → V → Prop}

theorem Transport.atom_move (e : M.Transport E) {v w : V} (a : E v w)
    {rel : X → X → Prop} (compat : ∀ {x y z t}, M.same x z → M.same y t → rel x y → rel z t)
    (i j : J) (h : M.atom rel v i j) : M.atom rel w i j := by
  obtain ⟨x,y,hx,hy,r⟩ := h
  obtain ⟨z,p,g⟩ := e.read a i x hx
  obtain ⟨t,q,k⟩ := e.read a j y hy
  exact ⟨z,t,p,q,compat g k r⟩

theorem Transport.move (e : M.Transport E) {v w : V} (a : E v w)
    {s : Syntax F J D} {T : Set (F × V)} {d : D}
    (old : ∀ p, s.depth p < d → ∀ v w, E v w → ((p,v) ∈ T ↔ (p,w) ∈ T))
    (c : View F J) (small : c.earlier d s.depth) : M.eval T v c → M.eval T w c := by
  cases c with
  | bad => exact id
  | equal i j =>
    exact e.atom_move a (rel:=M.same)
      (fun l r h => M.eqv.trans (M.eqv.symm l) (M.eqv.trans h r)) i j
  | member i j =>
    exact e.atom_move a (rel:=M.mem) (fun l r => (M.respects l r).mp) i j
  | neg p => exact (not_congr (old p small v w a)).mp
  | conj p q =>
    exact (and_congr (old p small.1 v w a) (old q small.2 v w a)).mp
  | ex i p =>
    rintro ⟨x,v',h,r⟩
    obtain ⟨w',k,g⟩ := e.change a i x x v' (M.eqv.refl x) h
    exact ⟨x,w',k,(old _ small _ _ g).mp r⟩

def Invariant (E : V → V → Prop) (T : Set (F × V)) (f : F) : Prop :=
  ∀ v w, E v w → ((f,v) ∈ T ↔ (f,w) ∈ T)

theorem Transport.invariant (e : M.Transport E) {s : Syntax F J D}
    {admitTable : Set (F × V) → Prop} {T : Set (F × V)}
    (truth : (M.step s admitTable).Solves T)
    (first : (∃ f, ¬ Invariant E T f) →
      ∃ f, ¬ Invariant E T f ∧ ∀ p, s.depth p < s.depth f → Invariant E T p) :
    ∀ f, Invariant E T f := by
  intro f
  by_contra h
  obtain ⟨p,bad,old⟩ := first ⟨f,h⟩
  apply bad
  intro v w a
  rw [truth.2 (p,v),truth.2 (p,w)]
  exact and_congr ⟨e.valid a p,e.valid (e.symm a) p⟩
    ⟨e.move (s:=s) a old _ (s.smaller p),e.move (s:=s) (e.symm a) old _ (s.smaller p)⟩

end Model
namespace Prefix
variable {P : Type} (g : Depth.Step D P)

/-- A table through depth d is checked on its entire claimed domain.
Entries above d cannot be used as earlier truth values. -/
def Through (d : D) (T : Set P) : Prop :=
  g.admitted T ∧ ∀ p, p ∈ T ↔ g.rank p ≤ d ∧ g.update T p

def Good (d : D) := ∃ T, Through g d T

/-- Search the domain of available codes. The set of all successful
tables itself need not be a set of the model. -/
def scan (cut : D → Prop) : Set P :=
  {p | ∃ d T, cut d ∧ Through g d T ∧ p ∈ T}

def extend (d : D) (A : Set P) : Set P :=
  {p | (g.rank p < d ∧ p ∈ A) ∨ (g.rank p = d ∧ g.update A p)}

/-- Two specific separation rules, plus least failure and least disagreement
for the displayed predicates. These assumptions do not posit any prefix
solution, correctness of the scans, or availability of arbitrary subsets. -/
structure Closure : Prop where
  search : ∀ d, g.admitted (scan g (fun i => i < d))
  append : ∀ d A, g.admitted A → g.admitted (extend g d A)
  full : g.admitted (scan g (fun _ => True))
  leastMissing : (∃ d, ¬ Good g d) → ∃ d, ¬ Good g d ∧ ∀ i, i < d → Good g i
  leastConflict : ∀ A B, g.admitted A → g.admitted B → ∀ cut : D → Prop,
    (cut = (fun _ => True) ∨ ∃ d, cut = (fun i => i ≤ d)) →
    (∃ p, cut (g.rank p) ∧ Depth.Disagrees A B p) →
    ∃ p, cut (g.rank p) ∧ Depth.Disagrees A B p ∧
      ∀ q, g.rank q < g.rank p → ¬ Depth.Disagrees A B q

variable {g}

theorem compatible (c : Closure g) {i j : D} {A B : Set P}
    (a : Through g i A) (b : Through g j B)
    (p : P) (u : g.rank p ≤ i) (v : g.rank p ≤ j) : p ∈ A ↔ p ∈ B := by
  by_contra bad
  obtain ⟨q,hq,err,prev⟩ := c.leastConflict A B a.1 b.1
    (fun d => d ≤ min i j) (.inr ⟨_,rfl⟩) ⟨p,le_min u v,bad⟩
  have lower : g.update A q ↔ g.update B q :=
    g.lower (fun r hr => Classical.byContradiction (prev r hr))
  obtain ⟨l,r⟩ := le_min_iff.mp hq
  apply err
  rw [a.2 q,b.2 q]
  exact and_congr (iff_of_true l r) lower

theorem scanned (c : Closure g) {d : D} {T : Set P} {cut : D → Prop}
    (t : Through g d T) (l : cut d)
    (p : P) (h : g.rank p ≤ d) : p ∈ scan g cut ↔ p ∈ T := by
  constructor
  · rintro ⟨i,A,_,a,e⟩
    exact (compatible c a t p ((a.2 p).mp e).1 h).mp e
  · exact fun hp => ⟨d,T,l,t,hp⟩

theorem scan_correct (c : Closure g) {cut : D → Prop}
    (good : ∀ i, cut i → Good g i) (p : P) (hp : cut (g.rank p)) :
    p ∈ scan g cut ↔ g.update (scan g cut) p := by
  obtain ⟨T,h⟩ := good _ hp
  rw [scanned c h hp p le_rfl,h.2 p]
  exact (and_iff_right le_rfl).trans (g.lower fun q l => (scanned c h hp q l.le).symm)

theorem progress (c : Closure g) (d : D) (prev : ∀ i, i < d → Good g i) : Good g d := by
  let A := scan g (fun i => i < d)
  let B := extend g d A
  have same (q : P) (l : g.rank q < d) : q ∈ A ↔ q ∈ B := by
    change q ∈ A ↔ (g.rank q < d ∧ q ∈ A) ∨ (g.rank q = d ∧ g.update A q)
    simp only [l,l.ne,true_and,false_and,or_false]
  refine ⟨B,c.append d A (c.search d),?_⟩
  intro p
  by_cases h : g.rank p ≤ d
  · have localEq : g.update A p ↔ g.update B p :=
      g.lower (fun q l => same q (l.trans_le h))
    rw [and_iff_right h,← localEq]
    rcases h.lt_or_eq with lt|eq
    · exact (same p lt).symm.trans (scan_correct c (cut:=fun i => i < d) prev p lt)
    · change ((g.rank p < d ∧ p ∈ A) ∨ (g.rank p = d ∧ g.update A p)) ↔ _
      simp [eq]
  · exact iff_of_false (fun h' => h (Or.elim h' (fun e => e.1.le) (fun e => e.1.le)))
      (fun h' => h h'.1)

theorem all (c : Closure g) (d : D) : Good g d := by
  by_contra bad
  obtain ⟨i,h,prev⟩ := c.leastMissing ⟨d,bad⟩
  exact h (progress c i prev)

theorem least (c : Closure g) : g.Least := by
  intro A B a b l
  obtain ⟨p,r⟩ := l
  obtain ⟨q,_,e,prev⟩ := c.leastConflict A B a.1 b.1 (fun _ => True)
    (.inl rfl) ⟨p,trivial,r⟩
  exact ⟨q,e,prev⟩

theorem existsUnique (c : Closure g) : ∃! A, g.Solves A := by
  let A := scan g (fun _ => True)
  have ok : g.Solves A :=
    ⟨c.full,fun p => scan_correct c (cut:=fun _ => True) (fun i _ => all c i) p trivial⟩
  exact ⟨A,ok,fun _ other => Depth.Step.unique (least c) other ok⟩

end Prefix

theorem truth_existsUnique (M : Model F V X J) (s : Syntax F J D)
    (admitTable : Set (F × V) → Prop) (c : Prefix.Closure (M.step s admitTable)) :
    ∃! T, admitTable T ∧ ∀ f v, (f,v) ∈ T ↔ M.valid f v ∧ M.eval T v (s.node f) := by
  obtain ⟨T,h,uniq⟩ := Prefix.existsUnique c
  exact ⟨T,⟨h.1,fun f v => h.2 (f,v)⟩,fun _ a => uniq _ ⟨a.1,fun p => a.2 p.1 p.2⟩⟩

namespace Scheduled

open Refine Uniform
variable {N I O K : Type} [LinearOrder N] [LinearOrder I] [LinearOrder O] {k : ℕ}

/-- Read at the designated depth on a fixed level, with the other parts of
the simultaneous dispatch free to handle equality and membership. -/
def addr (p : Passes N D) (x : Base N I k) (n : N) : Timed N I k D :=
  toLex (x,p.syntaxAt n)

def extract (p : Passes N D) (x : Base N I k) (s : Syntax F J N)
    (H : Timed N I k D → F × V → Prop) : Set (F × V) :=
  {q | H (addr p x (s.depth q.1)) q}

def body (p : Passes N D) (x : Base N I k) (s : Syntax F J N)
    (M : Model F V X J) (j : Timed N I k D) (q : F × V)
    (H : Timed N I k D → F × V → Prop) : Prop :=
  j = addr p x (s.depth q.1) ∧ M.valid q.1 q.2 ∧ M.eval (extract p x s H) q.2 (s.node q.1)

theorem correct (p : Passes N D) (x : Base N I k) (s : Syntax F J N)
    (M : Model F V X J) (H : Timed N I k D → F × V → Prop)
    (sol : ∀ f v, let j := addr p x (s.depth f); H j (f,v) ↔ body p x s M j (f,v) (prev H j)) :
    ∀ f v, (f,v) ∈ extract p x s H ↔ M.valid f v ∧ M.eval (extract p x s H) v (s.node f) := by
  intro f v
  let j := addr p x (s.depth f)
  have eq (q : F × V) (lt : s.depth q.1 < s.depth f) :
      q ∈ extract p x s (prev H j) ↔ q ∈ extract p x s H := by
    have l : addr p x (s.depth q.1) < j :=
      Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,p.syntax_order lt⟩)
    exact and_iff_right l
  exact (sol f v).trans ((and_iff_right rfl).trans
    (and_congr_right' (M.local_eval (s:=s) v eq _ (s.smaller f))))

/-- A second construction for a fixed domain. This theorem supplies the
semantic relation from a scheduled recursion, without claiming that the
relation already has a code in the local domain. -/
theorem build (slots : Space I D) (p : Passes N D) (x : Base N I k) (s : Syntax F J N)
    (M : Model F V X J) (codes : Rank.Family I K O)
    (A : Accum I) {cast : N → I} (hc : StrictMono cast)
    (R : Lex (Fin (k+2) → O) → F × V → Prop)
    (sol : ∀ j z, Monotone (ofLex j) →
      (R j z ↔ translate (A.stage cast codes.rank) (translate slots.place (body p x s M))
        j z (prev R j))) :
    ∃ T : Set (F × V), ∀ f v, (f,v) ∈ T ↔ M.valid f v ∧ M.eval T v (s.node f) := by
  obtain ⟨H,h⟩ := timed_recursion slots codes A hc (body p x s M) R sol
  exact ⟨extract p x s H,correct p x s M H (fun f v => h _ (f,v))⟩

end Scheduled

#print axioms Scheduled.build
#print axioms Model.Transport.invariant
#print axioms Prefix.progress
#print axioms Prefix.existsUnique
#print axioms truth_existsUnique
end OmegaY.PTO.Gap.Tarski
