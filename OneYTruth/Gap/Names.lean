import OneYTruth.Gap.Certificates

/-!
# Extensional term models from internal comparison tables (§9.1)

The generation order can be externally ill-founded. A table need only
compare candidate members from strictly older generations. We isolate
the specific least-counterexample and least-generation instances needed
below, without a well-foundedness hypothesis on all classes of names.
-/
namespace OmegaY.PTO.Gap.Names
open History Tarski Certificates

universe u
variable {I : Type u} [LinearOrder I] {X F V J N : Type}

/-- The raw data of the comparison step. In the second half of matching
the arguments of 'same' are still in left-to-right order. In particular
the equation does not assume symmetry. -/
structure Table (I : Type u) [LinearOrder I] (X : Type) where
  stage : X → I
  child : X → X → Prop
  old : ∀ {u x}, child u x → stage u < stage x
  same : X → X → Prop
  compare : ∀ x y, same x y ↔
    (∀ u, child u x → ∃ v, child v y ∧ same u v) ∧
    (∀ v, child v y → ∃ u, child u x ∧ same u v)

/-- Once the candidate-member fields are fixed, comparison itself
is an instance of the same local recursion used for syntax tables.
Both children decrease. Neither child has to be compared with the
other child's parent. -/
structure Candidates (I : Type u) [LinearOrder I] (X : Type) where
  stage : X → I
  child : X → X → Prop
  old : ∀ {u x}, child u x → stage u < stage x

namespace Candidates
variable (C : Candidates I X)

def schedule (adm : Set (X × X) → Prop) : Depth.Step I (X × X) where
  admitted := adm
  rank p := max (C.stage p.1) (C.stage p.2)
  update A p :=
    (∀ u, C.child u p.1 → ∃ v, C.child v p.2 ∧ (u,v) ∈ A) ∧
    (∀ v, C.child v p.2 → ∃ u, C.child u p.1 ∧ (u,v) ∈ A)
  lower := by
    intro A B p prev
    have earlier (u v) (a : C.child u p.1) (b : C.child v p.2) :
        (u,v) ∈ A ↔ (u,v) ∈ B :=
      prev _ (max_lt ((C.old a).trans_le (le_max_left _ _))
        ((C.old b).trans_le (le_max_right _ _)))
    refine and_congr (forall_congr' fun u => imp_congr_right fun a => ?_)
      (forall_congr' fun v => imp_congr_right fun b => ?_)
    · exact exists_congr fun v => and_congr_right (earlier u v a)
    · exact exists_congr fun u => and_congr_right fun a => earlier u v a b

def table {adm : Set (X × X) → Prop} {E : Set (X × X)}
    (t : (C.schedule adm).Solves E) : Table I X where
  stage := C.stage
  child := C.child
  old := C.old
  same x y := (x,y) ∈ E
  compare x y := t.2 (x,y)

theorem solve {I : Type} [LinearOrder I] (C : Candidates I X) {adm : Set (X × X) → Prop}
    (c : Prefix.Closure (C.schedule adm)) :
    ∃! E, (C.schedule adm).Solves E := Prefix.existsUnique c

end Candidates

namespace Table
variable (T : Table I X)

def member (u x : X) := ∃ v, T.child v x ∧ T.same u v

def Laws (i : I) : Prop :=
  (∀ x, T.stage x ≤ i → T.same x x) ∧
  (∀ x y, T.stage x ≤ i → T.stage y ≤ i → T.same x y → T.same y x) ∧
  (∀ x y z, T.stage x ≤ i → T.stage y ≤ i → T.stage z ≤ i →
    T.same x y → T.same y z → T.same x z)

/-- This step is local even for triples from different stages. In the
transitivity argument all three matched children are below i. -/
theorem step (i : I) (earlier : ∀ j, j < i → T.Laws j) : T.Laws i := by
  have sym {u v : X} (a : T.stage u < i) (b : T.stage v < i) (h : T.same u v) :
      T.same v u :=
    (earlier _ (max_lt a b)).2.1 _ _ (le_max_left _ _) (le_max_right _ _) h
  have chain {u v w : X} (a : T.stage u < i) (b : T.stage v < i) (c : T.stage w < i)
      (h : T.same u v) (k : T.same v w) : T.same u w :=
    (earlier _ (max_lt (max_lt a b) c)).2.2 _ _ _
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) h k
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have r (u) (p : T.child u x) : T.same u u :=
      (earlier _ ((T.old p).trans_le hx)).1 _ le_rfl
    exact (T.compare x x).mpr ⟨fun u p => ⟨u,p,r u p⟩,fun u p => ⟨u,p,r u p⟩⟩
  · intro x y hx hy h
    obtain ⟨l,r⟩ := (T.compare x y).mp h
    apply (T.compare y x).mpr
    constructor
    · intro v q
      obtain ⟨u,p,a⟩ := r v q
      exact ⟨u,p,sym ((T.old p).trans_le hx) ((T.old q).trans_le hy) a⟩
    · intro u p
      obtain ⟨v,q,a⟩ := l u p
      exact ⟨v,q,sym ((T.old p).trans_le hx) ((T.old q).trans_le hy) a⟩
  · intro x y z hx hy hz h k
    obtain ⟨l,r⟩ := (T.compare x y).mp h
    obtain ⟨s,t⟩ := (T.compare y z).mp k
    apply (T.compare x z).mpr
    constructor
    · intro u p
      obtain ⟨v,q,a⟩ := l u p
      obtain ⟨w,d,b⟩ := s v q
      exact ⟨w,d,chain ((T.old p).trans_le hx) ((T.old q).trans_le hy)
        ((T.old d).trans_le hz) a b⟩
    · intro w d
      obtain ⟨v,q,b⟩ := t w d
      obtain ⟨u,p,a⟩ := r v q
      exact ⟨u,p,chain ((T.old p).trans_le hx) ((T.old q).trans_le hy)
        ((T.old d).trans_le hz) a b⟩

/-- One specific least failure schema. The predicate concerns at most
three names bounded by the displayed stage. -/
def First : Prop := (∃ i, ¬T.Laws i) → ∃ i, ¬T.Laws i ∧ ∀ j, j < i → T.Laws j

theorem equivalence (f : T.First) : Equivalence T.same := by
  have all (i : I) : T.Laws i := by
    by_contra bad
    obtain ⟨j,no,old⟩ := f ⟨i,bad⟩
    exact no (T.step j old)
  exact ⟨fun x => (all (T.stage x)).1 _ le_rfl,
    fun {x y} => (all (max (T.stage x) (T.stage y))).2.1 x y (le_max_left _ _) (le_max_right _ _),
    fun {x y z} => (all (max (max (T.stage x) (T.stage y)) (T.stage z))).2.2 x y z
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)⟩


/-- Agreement of two comparison tables on all names below a cut.
The only least-failure instance involves the two supplied tables,
and only the raw child data below the cut need to agree. -/
def Agree (U : Table I X) (i : I) : Prop :=
  ∀ x y, T.stage x ≤ i → T.stage y ≤ i → (T.same x y ↔ U.same x y)

theorem compatible (U : Table I X) (cut : I)
    (raw : ∀ x, T.stage x < cut → ∀ u, T.child u x ↔ U.child u x)
    (least : (∃ i, i < cut ∧ ¬T.Agree U i) →
      ∃ i, i < cut ∧ ¬T.Agree U i ∧ ∀ j, j < i → T.Agree U j) :
    ∀ i, i < cut → T.Agree U i := by
  intro i l
  by_contra fail
  obtain ⟨d,h,bad,prev⟩ := least ⟨i,l,fail⟩
  apply bad
  intro x y hx hy
  have left := raw x (hx.trans_lt h)
  have right := raw y (hy.trans_lt h)
  have earlier (u v) (a : T.child u x) (b : T.child v y) : T.same u v ↔ U.same u v :=
    prev _ (max_lt ((T.old a).trans_le hx) ((T.old b).trans_le hy))
      u v (le_max_left _ _) (le_max_right _ _)
  rw [T.compare,U.compare]
  simp only [← left,← right]
  refine and_congr (forall_congr' fun u => imp_congr_right fun a => ?_)
    (forall_congr' fun v => imp_congr_right fun b => ?_)
  · exact exists_congr fun v => and_congr_right (earlier u v a)
  · exact exists_congr fun u => and_congr_right fun a => earlier u v a b


theorem compatible_member (U : Table I X) (cut : I)
    (raw : ∀ x, T.stage x < cut → ∀ u, T.child u x ↔ U.child u x)
    (least : (∃ i, i < cut ∧ ¬T.Agree U i) →
      ∃ i, i < cut ∧ ¬T.Agree U i ∧ ∀ j, j < i → T.Agree U j)
    (x y : X) (hx : T.stage x < cut) (hy : T.stage y < cut) :
    T.member x y ↔ U.member x y := by
  unfold member
  apply exists_congr
  intro v
  rw [← raw _ hy]
  exact and_congr_right fun a => T.compatible U cut raw least _ (max_lt hx ((T.old a).trans hy))
    x v (le_max_left _ _) (le_max_right _ _)

end Table

/-- The quotient depends only on comparison and its first-failure
instance. The least-birth instances used for regularity come later. -/
structure System (I : Type u) [LinearOrder I] (X : Type) extends Table I X where
  first : toTable.First

namespace System
variable (S : System I X)

theorem eqv : Equivalence S.same := S.equivalence S.first

theorem child_member {u x : X} (h : S.child u x) : S.member u x :=
  ⟨u,h,S.eqv.refl u⟩

theorem move {u x v y : X} (a : S.same u v) (b : S.same x y)
    (m : S.member u x) : S.member v y := by
  obtain ⟨w,h,k⟩ := m
  obtain ⟨z,g,l⟩ := ((S.compare x y).mp b).1 w h
  exact ⟨z,g,S.eqv.trans (S.eqv.symm a) (S.eqv.trans k l)⟩

theorem respects {u x v y : X} (a : S.same u v) (b : S.same x y) :
    S.member u x ↔ S.member v y :=
  ⟨S.move a b,S.move (S.eqv.symm a) (S.eqv.symm b)⟩

theorem compare_members (x y : X) :
    S.same x y ↔ ∀ u, S.member u x ↔ S.member u y := by
  refine ⟨fun h u => S.respects (S.eqv.refl u) h,fun h => (S.compare x y).mpr ⟨?_,?_⟩⟩
  · exact fun u p => (h u).mp (S.child_member p)
  · intro v q
    obtain ⟨u,p,a⟩ := (h v).mpr (S.child_member q)
    exact ⟨u,p,S.eqv.symm a⟩

def rel : Setoid X := ⟨S.same,S.eqv⟩
abbrev Obj := Quotient S.rel
def name (x : X) : S.Obj := Quotient.mk S.rel x

theorem onto : Function.Surjective S.name := Quotient.mk_surjective

theorem eq_name (x y : X) : S.name x = S.name y ↔ S.same x y :=
  @Quotient.eq X S.rel x y

def mem : S.Obj → S.Obj → Prop :=
  Quotient.lift₂ S.member (fun _ _ _ _ a b => propext (S.respects a b))

theorem mem_name (x y : X) : S.mem (S.name x) (S.name y) ↔ S.member x y := Iff.rfl

theorem mem_iff (a : S.Obj) (x : X) :
    S.mem a (S.name x) ↔ ∃ u, S.child u x ∧ S.name u = a := by
  obtain ⟨y,rfl⟩ := S.onto a
  rw [S.mem_name]
  exact exists_congr fun u => and_congr Iff.rfl ((S.eq_name y u).symm.trans eq_comm)

theorem extensional {a b : S.Obj} (same : ∀ z, S.mem z a ↔ S.mem z b) : a = b := by
  obtain ⟨x,rfl⟩ := S.onto a
  obtain ⟨y,rfl⟩ := S.onto b
  exact (S.eq_name _ _).mpr ((S.compare_members _ _).mpr fun u => same (S.name u))

/-- The level at i contains objects with *some* earlier representative.
A duplicate produced at a later stage has no effect on this set. -/
def level (i : I) : Set S.Obj := {a | ∃ x, S.stage x < i ∧ S.name x = a}

theorem nested {i j : I} (le : i ≤ j) : S.level i ⊆ S.level j := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,h.trans_le le,rfl⟩

theorem earlier {x : X} {a : S.Obj} (h : S.mem a (S.name x)) : a ∈ S.level (S.stage x) := by
  obtain ⟨u,p,rfl⟩ := (S.mem_iff _ _).mp h
  exact ⟨u,S.old p,rfl⟩

theorem transitive {i : I} {a b : S.Obj} (h : S.mem a b) (bIn : b ∈ S.level i) :
    a ∈ S.level i := by
  obtain ⟨x,l,rfl⟩ := bIn
  exact S.nested l.le (S.earlier h)

theorem limit (i : I) (lim : ¬∃ j, Next j i) (x : S.Obj) :
    x ∈ S.level i ↔ ∃ j, j < i ∧ x ∈ S.level j := by
  constructor
  · rintro ⟨u,h,rfl⟩
    have more : ∃ j, j < i ∧ S.stage u < j := by
      by_contra no
      exact lim ⟨_,h,fun b hb => le_of_not_gt fun l => no ⟨b,hb,l⟩⟩
    obtain ⟨j,l,t⟩ := more
    exact ⟨j,l,u,t,rfl⟩
  · rintro ⟨j,l,h⟩
    exact S.nested l.le h


/-- Both searches are bounded by the generation of a fixed raw
parameter. Neither ranges over arbitrary external predicates. -/
structure Minima : Prop where
  representative : ∀ x, ∃ y, S.same y x ∧ S.stage y ≤ S.stage x ∧
    ∀ z, S.stage z < S.stage y → ¬S.same z x
  element : ∀ x, (∃ u, S.child u x) → ∃ y, S.stage y < S.stage x ∧ S.member y x ∧
    ∀ z, S.stage z < S.stage y → ¬S.member z x

def Born (a : S.Obj) (i : I) : Prop :=
  (∃ x, S.name x = a ∧ S.stage x = i) ∧ a ∉ S.level i

theorem born_exists (m : S.Minima) (a : S.Obj) : ∃ i, S.Born a i := by
  obtain ⟨x,rfl⟩ := S.onto a
  obtain ⟨y,e,_,least⟩ := m.representative x
  refine ⟨_,⟨y,(S.eq_name y x).mpr e,rfl⟩,?_⟩
  rintro ⟨z,l,h⟩
  exact least z l ((S.eq_name z x).mp h)

theorem born_test {a : S.Obj} {i : I} (h : S.Born a i) (j : I) :
    a ∈ S.level j ↔ i < j := by
  constructor
  · intro p
    exact lt_of_not_ge fun l => h.2 (S.nested l p)
  · intro l
    obtain ⟨x,e,rfl⟩ := h.1
    exact ⟨x,l,e⟩

theorem born_unique {a : S.Obj} {i j : I} (l : S.Born a i) (r : S.Born a j) :
    i = j :=
  le_antisymm (le_of_not_gt fun h => l.2 ((S.born_test r _).mpr h))
    (le_of_not_gt fun h => r.2 ((S.born_test l _).mpr h))

theorem born_older {a b : S.Obj} {i j : I} (l : S.Born a i) (r : S.Born b j)
    (h : S.mem a b) : i < j := by
  obtain ⟨x,rfl,rfl⟩ := r.1
  exact (S.born_test l _).mp (S.earlier h)

/-- It is important to minimize among all representatives of members,
not just the selected candidate names in x. -/
theorem regular (m : S.Minima) (a : S.Obj) (non : ∃ u, S.mem u a) :
    ∃ u, S.mem u a ∧ ∀ v, S.mem v u → ¬S.mem v a := by
  obtain ⟨x,rfl⟩ := S.onto a
  obtain ⟨u,p⟩ := non
  obtain ⟨t,q,_⟩ := (S.mem_iff _ _).mp p
  obtain ⟨y,_,b,least⟩ := m.element x ⟨t,q⟩
  refine ⟨S.name y,b,?_⟩
  intro v h both
  obtain ⟨z,l,rfl⟩ := S.earlier h
  exact least z l both

/-- The same witness works for each level in which a occurs. -/
theorem level_regular (m : S.Minima) {a : S.Obj} {i : I} (inside : a ∈ S.level i)
    (non : ∃ u, S.mem u a) :
    ∃ u ∈ S.level i, S.mem u a ∧ ∀ v, S.mem v u → ¬S.mem v a := by
  obtain ⟨u,h,k⟩ := S.regular m a non
  exact ⟨u,S.transitive h inside,h,k⟩

/-- At a fixed level the representative sort contains only old names.
No many-to-one representative choice on internal sequences is required. -/
abbrev Old (i : I) := {x : X // S.stage x < i}

def proj (i : I) (x : S.Old i) : S.level i :=
  ⟨S.name x.val,x.val,x.property,rfl⟩

theorem proj_onto (i : I) : Function.Surjective (S.proj i) := by
  rintro ⟨a,x,h,rfl⟩
  exact ⟨⟨x,h⟩,rfl⟩

def model (i : I) (ok : F → V → Prop) (read : V → J → S.Old i → Prop)
    (assign : V → J → S.Old i → V → Prop) (change : ∀ v j x, ∃ w, assign v j x w) :
    Tarski.Model F V (S.Old i) J where
  valid := ok
  read := read
  assign := assign
  exists_update := change
  same x y := S.same x.val y.val
  mem x y := S.member x.val y.val
  eqv := ⟨fun x => S.eqv.refl x.val,fun h => S.eqv.symm h,fun h k => S.eqv.trans h k⟩
  respects a b := S.respects a b

/-- Atomic facts commute with projection to a level and with extension
to any later level. No claim of elementarity for quantifiers is made. -/
theorem atomic (i : I) (x y : S.Old i) :
    (S.proj i x = S.proj i y ↔ S.same x.val y.val) ∧
    (S.mem (S.proj i x).val (S.proj i y).val ↔ S.member x.val y.val) :=
  ⟨Subtype.ext_iff.trans (S.eq_name _ _),Iff.rfl⟩

def extend {i j : I} (h : i ≤ j) (x : S.Old i) : S.Old j :=
  ⟨x.val,x.property.trans_le h⟩

theorem extension {i j : I} (h : i ≤ j) (x y : S.Old i) :
    ((S.proj i x = S.proj i y) ↔ S.proj j (S.extend h x) = S.proj j (S.extend h y)) ∧
    (S.mem (S.proj i x).val (S.proj i y).val ↔
      S.mem (S.proj j (S.extend h x)).val (S.proj j (S.extend h y)).val) :=
  ⟨(S.atomic i x y).1.trans (S.atomic j (S.extend h x) (S.extend h y)).1.symm,Iff.rfl⟩


/-- A code supports partial lookup and one internal update. This does
not postulate that every external map on J has an internal code. -/
structure Lookup (i : I) (V J : Type) where
  get : V → J → Option (S.Old i)
  put : V → J → S.Old i → V
  here : ∀ v j x, get (put v j x) j = some x
  other : ∀ v j x k, k ≠ j → get (put v j x) k = get v k

namespace Lookup
variable {S} {i : I} (L : S.Lookup i V J)
def agree (v w : V) : Prop :=
  ∀ j, (L.get v j).map (S.proj i) = (L.get w j).map (S.proj i)

def semantic (ok : F → V → Prop) : Tarski.Model F V (S.Old i) J :=
  S.model i ok (fun v j x => L.get v j = some x) (fun v j x w => L.put v j x = w)
    (fun _ _ _ => ⟨_,rfl⟩)

theorem transport {ok : F → V → Prop}
    (legal : ∀ v w, L.agree v w → ∀ f, ok f v → ok f w) :
    (L.semantic ok).Transport L.agree := by
  refine ⟨fun h j => (h j).symm, fun h => legal _ _ h, ?_, ?_⟩
  · intro v w h j x r
    change L.get v j = some x at r
    have e := h j
    rw [r] at e
    cases q : L.get w j with
    | none => rw [q] at e; contradiction
    | some y =>
      rw [q] at e
      exact ⟨y,q,(S.atomic i x y).1.mp (Option.some.inj e)⟩
  · intro v w h j x y v' same edit
    change L.put v j x = v' at edit
    subst v'
    refine ⟨L.put w j y,rfl,fun k => ?_⟩
    by_cases e : k = j
    · subst k
      rw [L.here,L.here]
      exact congrArg some ((S.atomic i x y).1.mpr same)
    · rw [L.other _ _ _ _ e,L.other _ _ _ _ e]
      exact h k

theorem invariant [LinearOrder N] {ok : F → V → Prop} {s : Tarski.Syntax F J N}
    {adm : Set (F × V) → Prop} {T : Set (F × V)}
    (legal : ∀ v w, L.agree v w → ∀ f, ok f v → ok f w)
    (truth : ((L.semantic ok).step s adm).Solves T)
    (first : (∃ f, ¬ Model.Invariant L.agree T f) →
      ∃ f, ¬ Model.Invariant L.agree T f ∧
        ∀ p, s.depth p < s.depth f → Model.Invariant L.agree T p) :
    ∀ f, Model.Invariant L.agree T f :=
  (L.transport legal).invariant truth first

end Lookup

section Def
variable [LinearOrder N] (A : Certificates.Data I S.Obj F J V N)

/-- The clause evaluated on one quotient element at an old row.
All valuation and truth tests are over this row only. -/
def select (i : I) (r : Entry S.Obj F V) (f : F) (v : V) (x : S.Obj) :=
  ∃ w ∈ r.values, (A.structureAt i r.domain r.values).assign v (A.free f) x w ∧
    (f,w) ∈ r.truth

def describes (i : I) (r : Entry S.Obj F V) (f : F) (v : V) (x : X) :=
  ∀ y, S.child y x ↔ S.stage y < i ∧ S.select A i r f v (S.name y)

/-- One local constructor for each formula and legal parameter code,
one decoding rule for a new term and the single atomic formula
'variable ∈ parameter' for old objects. -/
structure Generation (i : I) (r : Entry S.Obj F V) : Prop where
  dom : r.domain = S.level i
  members : A.member = S.mem
  decode : ∀ x, S.stage x = i →
    ∃ f v, A.params i r f v ∧ S.describes A i r f v x
  build : ∀ f v, A.params i r f v →
    ∃ x, S.stage x = i ∧ S.describes A i r f v x
  atomic : ∀ x ∈ r.domain, ∃ f v, A.params i r f v ∧
    ∀ y ∈ r.domain, S.select A i r f v y ↔ S.mem y x

variable {S A} {i j : I} {r : Entry S.Obj F V}

theorem Generation.names (g : S.Generation A i r) {f v x}
    (h : S.describes A i r f v x) : A.name i j r f v (S.name x) := by
  intro a
  rw [g.members,S.mem_iff]
  change (∃ y, S.child y x ∧ S.name y = a) ↔ a ∈ r.domain ∧ S.select A i r f v a
  rw [g.dom]
  constructor
  · rintro ⟨y,p,rfl⟩
    obtain ⟨l,q⟩ := (h y).mp p
    exact ⟨⟨y,l,rfl⟩,q⟩
  · rintro ⟨⟨y,l,rfl⟩,p⟩
    exact ⟨y,(h y).mpr ⟨l,p⟩,rfl⟩

theorem Generation.successor (g : S.Generation A i r) (next : Next i j) (a : S.Obj) :
    a ∈ S.level j ↔ A.defined i j r a := by
  constructor
  · rintro ⟨x,l,rfl⟩
    rcases (next.2 _ l).lt_or_eq with earlier | eq
    · have old : S.name x ∈ r.domain := g.dom.symm ▸ (show S.name x ∈ S.level i from ⟨x,earlier,rfl⟩)
      obtain ⟨f,v,p,h⟩ := g.atomic _ old
      refine ⟨f,v,p,fun a => ?_⟩
      rw [g.members]
      constructor
      · intro m
        have inside : a ∈ r.domain := by
          rw [g.dom]
          exact S.transitive m ⟨x,earlier,rfl⟩
        exact ⟨inside,(h a inside).mpr m⟩
      · exact fun q => (h a q.1).mp q.2
    · obtain ⟨f,v,p,h⟩ := g.decode x eq
      exact ⟨f,v,p,g.names h⟩
  · rintro ⟨f,v,p,h⟩
    obtain ⟨x,l,k⟩ := g.build f v p
    have b : A.name i j r f v (S.name x) := g.names k
    refine ⟨x,l.trans_lt next.1,S.extensional (fun y => ?_)⟩
    rw [← g.members]
    exact (b y).trans (h y).symm


/-- The graph test from §9.2 follows from the local Tarski checks
and the term constructors. This concerns an arbitrary supplied graph,
without claiming that the graph itself already has an object code. -/
theorem check {cut : I} {H : Rows I S.Obj F V}
    (scope : ∀ ⦃i r⦄, H i r → i ≤ cut)
    (total : ∀ i, i ≤ cut → ∃ r, H i r)
    (single : ∀ ⦃i r s⦄, H i r → H i s → r = s)
    (localRow : ∀ ⦃i r⦄, H i r → A.Local i r)
    (gen : ∀ ⦃i r⦄, H i r → S.Generation A i r) :
    A.Check cut H := by
  refine ⟨scope,total,single,localRow,?_,?_,?_⟩
  · intro i r now lim x
    rw [(gen now).dom,S.limit i lim x]
    constructor
    · rintro ⟨j,l,h⟩
      obtain ⟨s,p⟩ := total j (l.le.trans (scope now))
      exact ⟨j,l,s,p,(gen p).dom.symm ▸ h⟩
    · rintro ⟨j,l,s,p,h⟩
      exact ⟨j,l,(gen p).dom ▸ h⟩
  · intro i j r s n prev now x h
    rw [(gen now).dom] at h
    exact ((gen prev).successor n x).mp h
  · intro i j r s n prev now f v p x h
    rw [(gen now).dom]
    exact ((gen prev).successor n x).mpr ⟨f,v,p,h⟩

end Def

end System
#print axioms Candidates.solve
#print axioms Table.compatible_member
#print axioms Table.equivalence
#print axioms Table.compatible
#print axioms System.extensional
#print axioms System.born_older
#print axioms System.regular
#print axioms System.level_regular
#print axioms System.Lookup.invariant
#print axioms System.Generation.successor
#print axioms System.check
end OmegaY.PTO.Gap.Names
