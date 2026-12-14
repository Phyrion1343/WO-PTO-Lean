import OmegaY.Reflection.Skolem
import OneYTruth.OmegaPTO.Transport
import OneYTruth.OmegaPTO.FormulaAudit
import Mathlib.Order.Shrink
import Mathlib.Data.Countable.Small

/-!
# A finite-band hull in the old head

Only *positive* finite diagrams at the original endpoint are selected.
A fixed prefix can occur among their parameters, but the cut itself is
never a required parameter. The monotonicity of template evaluation then
allows the endpoint-stability induction to avoid selecting counterexamples.

This is an external well-founded calculation. The last section singles out
the two real codes needed for standard-number semantics. No internal
derivation in a first-order set calculus is asserted here.
-/
namespace OmegaY.PTO.Gap.Hull
open OmegaY.Reflection OmegaY.Keys
universe u v w
variable {X : Type u} [LinearOrder X] {a γ : X}

/-- Closing under a countable family of finite operations and taking
predecessors. The argument is independent of the relation to be built. -/
structure Algebra (X : Type u) (C : Type v) where
  arity : C → ℕ
  op : ∀ c, (Fin (arity c) → X) → X

namespace Algebra
variable {C : Type v} (A : Algebra X C)

def next (s : Set X) : Set X :=
  s ∪ (⋃ z ∈ s, Set.Iio z) ∪
  ⋃ c : C, Set.range (fun t : Fin (A.arity c) → s => A.op c fun i => (t i).val)

def stages (γ : X) : ℕ → Set X
  | 0 => {γ}
  | n+1 => A.next (stages γ n)

def generated (γ : X) : Set X := ⋃ n, A.stages γ n

theorem stages_mono (γ : X) : Monotone (A.stages γ) :=
  monotone_nat_of_le_succ (fun _ _ h => Or.inl (Or.inl h))

theorem down {x z : X} (h : z ∈ A.generated γ) (lt : x < z) :
    x ∈ A.generated γ := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr (Set.mem_biUnion hn lt))⟩

theorem together {n : ℕ} (t : Fin n → X) (h : ∀ i, t i ∈ A.generated γ) :
    ∃ m, ∀ i, t i ∈ A.stages γ m := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h 0)
    obtain ⟨k,hk⟩ := ih (fun i => t i.succ) (fun i => h i.succ)
    refine ⟨max j k,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact A.stages_mono γ (le_max_left j k) hj
    | succ i => exact A.stages_mono γ (le_max_right j k) (hk i)

theorem closed (c : C) (t : Fin (A.arity c) → X) (h : ∀ i, t i ∈ A.generated γ) :
    A.op c t ∈ A.generated γ := by
  obtain ⟨n,hn⟩ := A.together t h
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inr (Set.mem_iUnion.mpr
    ⟨c,fun i => ⟨t i,hn i⟩,rfl⟩)⟩

def BoundedAt (a : X) : Prop :=
  ∀ c (t : Fin (A.arity c) → X), Bounded t a → A.op c t < a

theorem stages_below (bd : A.BoundedAt a) (l : γ < a) (n : ℕ) :
    A.stages γ n ⊆ Set.Iio a := by
  induction n with
  | zero => exact Set.singleton_subset_iff.mpr l
  | succ n ih =>
    rintro x ((h|h)|h)
    · exact ih h
    · obtain ⟨z,hz,lt⟩ := Set.mem_iUnion₂.mp h
      exact lt_trans lt (ih hz)
    · obtain ⟨c,t,rfl⟩ := Set.mem_iUnion.mp h
      exact bd c _ (fun i => ih (t i).property)

theorem small [Countable C] (bd : A.BoundedAt a) (l : γ < a)
    (hc : ∀ x, x < a → (Set.Iio x).Countable) : (A.generated γ).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.countable_singleton γ
  | succ n ih =>
    letI := ih.to_subtype
    exact (ih.union (ih.biUnion (fun x hx => hc x (A.stages_below bd l n hx)))).union
      (Set.countable_iUnion (fun c : C => Set.countable_range
        (fun t : Fin (A.arity c) → A.stages γ n => A.op c fun i => (t i).val)))

/-- The only non-exhaustion test needed is for the particular term
range. This version does not posit that all external sequences are old. -/
theorem cut [WellFoundedLT X] (miss : ∃ z, z < a ∧ z ∉ A.generated γ) :
    ∃ δ, γ < δ ∧ δ < a ∧ A.generated γ = Set.Iio δ ∧ A.BoundedAt δ := by
  let s := {x | x < a ∧ x ∉ A.generated γ}
  have ne : s.Nonempty := miss
  let δ := wellFounded_lt.min s ne
  have p : δ < a ∧ δ ∉ A.generated γ := wellFounded_lt.min_mem s ne
  have eq : A.generated γ = Set.Iio δ := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x δ with h|h|h
      · exact h
      · exact (p.2 (h ▸ hx)).elim
      · exact (p.2 (A.down hx h)).elim
    · intro hx
      by_contra h
      exact wellFounded_lt.not_lt_min s (show x ∈ s from ⟨lt_trans hx p.1,h⟩) hx
  have seed : γ ∈ A.generated γ := Set.mem_iUnion.mpr ⟨0,rfl⟩
  refine ⟨δ,by rwa [eq] at seed,p.1,eq,?_⟩
  intro c t ht
  have mem := A.closed c t (γ := γ) (fun j => by rw [eq]; exact ht j)
  rwa [eq] at mem

end Algebra

/-- NoEnum refers to enumerations of the old segment. -/
def NoEnum (a : X) : Prop := ¬ ∃ f : ℕ → Set.Iio a, Function.Surjective f

theorem NoEnum.omits (ne : NoEnum a) (l : γ < a)
    {s : Set X} (hs : s.Countable) : ∃ z, z < a ∧ z ∉ s := by
  by_contra! h
  exact ne ((Set.countable_iff_exists_surjective (show (Set.Iio a).Nonempty from ⟨γ,l⟩)).mp
    (hs.mono (fun x hx => h x hx)))


variable [OrderBot X] [WellFoundedLT X]

section Select
variable {P : Type v} [LinearOrder P] [WellFoundedLT P] (S : KeySyntax.{u,v,w} X P)

/-- The entire tuple comes from a single least witness. Its definition
does not require a well-order of a powerset of the head. -/
noncomputable def leastTuple {n k : ℕ} (q : Query S n k)
    (a : X) (params : Fin (n+k) → X) : Fin n → X := by
  classical
  let s := {v : Lex (Fin n → X) | q.Realizes S a params (ofLex v)}
  exact if h : s.Nonempty then ofLex (wellFounded_lt.min s h) else fun _ => ⊥

theorem leastTuple_spec {n k : ℕ} (q : Query S n k)
    (a : X) (params : Fin (n+k) → X) (ex : ∃ f, q.Realizes S a params f) :
    q.Realizes S a params (leastTuple S q a params) ∧
    ∀ f, q.Realizes S a params f → toLex (leastTuple S q a params) ≤ toLex f := by
  let s := {v : Lex (Fin n → X) | q.Realizes S a params (ofLex v)}
  have ne : s.Nonempty := by
    obtain ⟨f,h⟩ := ex
    exact ⟨toLex f,h⟩
  unfold leastTuple
  dsimp only
  rw [dif_pos ne]
  exact ⟨wellFounded_lt.min_mem s ne,fun f h =>
    le_of_not_gt (wellFounded_lt.not_lt_min s (show toLex f ∈ s from h))⟩

noncomputable def selectors (a : X) : Algebra X (SkolemCode S) where
  arity c := c.1 + c.2.1
  op c p := leastTuple S c.2.2.1 a p c.2.2.2

theorem selectors_below (pos : ⊥ < a) : (selectors S a).BoundedAt a := by
  rintro ⟨n,k,q,i⟩ t _
  change leastTuple S q a t i < a
  by_cases ex : ∃ f, q.Realizes S a t f
  · exact (leastTuple_spec S q a t ex).1.2.1 i
  · have empty : ¬ {v : Lex (Fin n → X) | q.Realizes S a t (ofLex v)}.Nonempty :=
      fun ⟨v,h⟩ => ex ⟨ofLex v,h⟩
    unfold leastTuple
    rw [dif_neg empty]
    exact pos

theorem master {δ : X} (pos : ⊥ < δ) (bd : (selectors S a).BoundedAt δ) :
    MasterClosed S δ a := by
  classical
  intro n G N f anchors mono small internal needs below
  let q : Query S n anchors.length := ⟨G,N,fun i => decide (f i < δ)⟩
  let params : Fin (n + anchors.length) → X :=
    Fin.addCases (fun i => if f i < δ then f i else ⊥) (fun j => anchors.get j)
  have bound : Bounded params δ := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [params,Fin.addCases_left]
      split
      · assumption
      · exact pos
    | right j =>
      simp only [params,Fin.addCases_right]
      exact below _ (List.get_mem _ _)
  have realizes : q.Realizes S a params f := by
    refine ⟨mono,small,internal,needs,?_,?_⟩
    · intro i hi
      have l : f i < δ := of_decide_eq_true hi
      simp [params,l]
    · intro i hi j
      have l : ¬ f i < δ := of_decide_eq_false hi
      simpa only [params,Fin.addCases_right] using
        lt_of_lt_of_le (below _ (List.get_mem anchors j)) (le_of_not_gt l)
  let g := leastTuple S q a params
  have good : q.Realizes S a params g := (leastTuple_spec S q a params ⟨f,realizes⟩).1
  refine ⟨g,good.1,fun i => bd ⟨n,anchors.length,q,i⟩ params bound,?_,?_,
    good.2.2.1,good.2.2.2.1⟩
  · intro i l
    simpa [params,l] using good.2.2.2.2.1 i (decide_eq_true l)
  · intro i hi p hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    simpa [params] using good.2.2.2.2.2 i (decide_eq_false (not_lt_of_ge hi)) j

/-- Local form. If this one range omits an old point, the closure
gives every legal request between the new cut and the original top,
and endpoint agreement at each strictly smaller left endpoint. -/
theorem reach (miss : ∃ z, z < a ∧ z ∉ (selectors S a).generated γ) :
    ∃ δ, γ < δ ∧ δ < a ∧ (∀ q, R S q δ a) ∧
      ∀ q z, z < δ → (R S q z δ ↔ R S q z a) := by
  obtain ⟨δ,l,h,_,bd⟩ := (selectors S a).cut miss
  have m := master S (bot_le.trans_lt l) bd
  exact ⟨δ,l,h,initial_supply S h m,endpoint_stability S h m⟩

theorem two_cuts [∀ n, Countable (S.Template n)] (pos : ⊥ < a)
    (none : NoEnum a) (old : ∀ x, x < a → (Set.Iio x).Countable) :
    ∃ p E, p < E ∧ E < a ∧ ∀ q, R S q p E := by
  have get (x) (l : x < a) :=
    reach S (none.omits l ((selectors S a).small (selectors_below S pos) l old))
  obtain ⟨p,_,pa,good,_⟩ := get ⊥ pos
  obtain ⟨E,pe,ea,_,stable⟩ := get p pa
  exact ⟨p,E,pe,ea,fun q => (stable q p pe).mpr (good q)⟩

end Select


section Band
variable {K r n : ℕ}

abbrev Profile (K r : ℕ) (X : Type u) := Lex (Fin r × Key K X)

def grid (K r : ℕ) (X : Type u) [LinearOrder X] : KeySyntax X (Profile K r X) where
  Template n := Fin r × Template K n
  eval t f := toLex (t.1,eval t.2 f)
  monotone_eval := by
    intro n t f g h
    exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,eval_mono t.2 h⟩)

instance templates (K r n : ℕ) : Countable ((grid K r X).Template n) :=
  inferInstanceAs (Countable (Fin r × Template K n))

abbrev row (i : Fin r) (q : Key K X) := R (grid K r X) (toLex (i,q))

private theorem tabulate {B C : Type*} [Finite B] (p : B → Prop) (f : ∀ b, p b → C) :
    ∃ L : List C, ∀ c, c ∈ L ↔ ∃ b, ∃ h : p b, f b h = c := by
  classical
  letI := Fintype.ofFinite (Subtype p)
  refine ⟨Finset.univ.toList.map (fun b : Subtype p => f b.val b.property),fun c => ?_⟩
  simp

omit [OrderBot X] in
theorem complete (f : Fin n → X) (s : StrictMono f) (c : Fin n)
    {u : X} (b : ∀ z, f z < u) {i : Fin r} {q : Key K X} (ctrl : row i q (f c) u) :
    ∃ g : Fin n → X, StrictMono g ∧ (∀ z, g z < f c) ∧ (∀ z, z < c → g z = f z) ∧
      (∀ j (t : Template K n) a z, row j (eval t f) (f a) (f z) →
        row (r := r) j (eval t g) (g a) (g z)) ∧
      (∀ j (t : Template K n) a, Earlier j.val (eval t f) i.val q →
        row j (eval t f) (f a) u → row (r := r) j (eval t g) (g a) (f c)) := by
  let S := grid K r X
  obtain ⟨G,ge⟩ := tabulate (fun e : Fin r × Template K n × Fin n × Fin n =>
    row e.1 (eval e.2.1 f) (f e.2.2.1) (f e.2.2.2)) (fun e h =>
    (⟨(e.1,e.2.1),e.2.2.1,e.2.2.2,s.lt_iff_lt.mp (lower_lt S h)⟩ : InternalAtom S n))
  obtain ⟨N,ne⟩ := tabulate (fun e : Fin r × Template K n × Fin n =>
    Earlier e.1.val (eval e.2.1 f) i.val q ∧ row e.1 (eval e.2.1 f) (f e.2.2) u)
    (fun e _ => (⟨(e.1,e.2.1),e.2.2⟩ : TopAtom S n))
  have ig : InternalHolds S (R S) G f := by
    intro e h
    obtain ⟨x,p,rfl⟩ := (ge e).mp h
    exact p
  have nk : KeysBelow S N f (toLex (i,q)) := by
    intro e h
    obtain ⟨x,p,rfl⟩ := (ne e).mp h
    apply Prod.Lex.lt_iff.mpr
    rcases p.1 with l|⟨eq,l⟩
    · exact .inl l
    · exact .inr ⟨Fin.ext eq,l⟩
  have ih : TopHolds S (R S) N f u := by
    intro e h
    obtain ⟨x,p,rfl⟩ := (ne e).mp h
    exact p.2
  obtain ⟨g,gs,gb,fix,_,inn,out⟩ := finite_reflection S G N f c s b ig nk ih ctrl
  refine ⟨g,gs,gb,fix,?_,?_⟩
  · intro j t a z p
    exact inn ⟨(j,t),a,z,s.lt_iff_lt.mp (lower_lt S p)⟩
      ((ge _).mpr ⟨(j,t,a,z),p,rfl⟩)
  · intro j t a l p
    exact out ⟨(j,t),a⟩ ((ne _).mpr ⟨(j,t,a),⟨l,p⟩,rfl⟩)


/-- Read an old initial segment at an arbitrary universe level. -/
structure Segment (Y : Type v) [LinearOrder Y] (X : Type u) [LinearOrder X] where
  e : Y → X
  inc : StrictMono e
  p : Y
  E : Y
  lt : p < E
  bound : ∀ z, e z ≤ e E
  fill : ∀ z, z < e E → ∃ y, e y = z

variable {Y : Type v} [LinearOrder Y]

def Segment.bands (d : Segment Y X)
    (good : ∀ i : Fin r, row i (high K X) (d.e d.p) (d.e d.E)) : Bands K r Y where
  R j q x y := ∃ l : j < r, Fits q x ∧ row ⟨j,l⟩ (mapKey d.e q) (d.e x) (d.e y)
  p := d.p
  E := d.E
  lt := d.lt
  valid := by
    rintro i q x y ⟨h,f,w⟩
    exact ⟨h,f,d.inc.lt_iff_lt.mp (lower_lt _ w)⟩
  initial := fun i h => ⟨h,high_fits _,good ⟨i,h⟩⟩
  weaken := by
    rintro i q t x y ⟨h,_,w⟩ f l
    refine ⟨h,f,key_weaken _ ?_ w⟩
    exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,(mapKey_strict d.inc).monotone l⟩)
  reflect := by
    rintro n f c i q u fs b ⟨hi,_,ctrl⟩
    obtain ⟨g,s,gb,fix,inn,ends⟩ := complete (d.e ∘ f) (d.inc.comp fs) c
      (fun a => d.inc (b a)) ctrl
    choose v hv using fun a => d.fill (g a) ((gb a).trans_le (d.bound (f c)))
    have m : StrictMono v := fun {a z} t => d.inc.lt_iff_lt.mp (by rw [hv,hv]; exact s t)
    have eq : d.e ∘ v = g := funext hv
    refine ⟨v,m,fun a => d.inc.lt_iff_lt.mp (by rw [hv]; exact gb a),
      fun a l => d.inc.injective ((hv a).trans (fix a l)),?_,?_⟩
    · rintro j t a z ⟨hj,p,h⟩
      refine ⟨hj,fits_move fs m p,?_⟩
      rw [map_eval,eq,hv,hv]
      rw [map_eval] at h
      exact inn _ _ _ _ h
    · rintro j t a l ⟨hj,p,h⟩
      refine ⟨hj,fits_move fs m p,?_⟩
      rw [map_eval,eq,hv]
      rw [map_eval] at h
      apply ends _ _ _ _ h
      rcases l with lt|⟨e,lt⟩
      · exact .inl lt
      · have hlt := mapKey_strict d.inc lt
        rw [map_eval] at hlt
        exact .inr ⟨e,hlt⟩

omit [OrderBot X] in
def segment {p E : X} (l : p < E) : Segment (Set.Iic E) X where
  e := Subtype.val
  inc := fun _ _ lt => lt
  p := ⟨p,l.le⟩
  E := ⟨E,le_rfl⟩
  lt := l
  bound z := z.property
  fill z h := ⟨⟨z,h.le⟩,rfl⟩

/-- A pair of old cuts in the finite grid already suffices. The grid
has exactly K root positions, with no additional frozen coordinate. -/
theorem bands (K r : ℕ) (pos : ⊥ < a) (ne : NoEnum a)
    (old : ∀ x, x < a → (Set.Iio x).Countable) :
    ∃ p E, p < E ∧ E < a ∧ ∃ W : Bands K r (Set.Iic E),
      W.p.val = p ∧ W.E.val = E ∧
      ∀ j q x y, W.R j q x y ↔ ∃ l : j < r,
        Fits q x ∧ row ⟨j,l⟩ (mapKey Subtype.val q) x.val y.val := by
  obtain ⟨p,E,l,h,w⟩ := two_cuts (grid K r X) pos ne old
  exact ⟨p,E,l,h,(segment l).bands (K:=K) (r:=r) (fun i => w (toLex (i,high K X))),
    rfl,rfl,fun _ _ _ _ => Iff.rfl⟩

theorem hasBands (K r : ℕ) (pos : ⊥ < a) (ne : NoEnum a)
    (old : ∀ x, x < a → (Set.Iio x).Countable) : HasBands K r := by
  obtain ⟨p,E,l,h,w⟩ := two_cuts (grid K r X) pos ne old
  let S := Set.Iic E
  have small : S.Countable := by
    exact ((old E h).insert E).mono fun x hx => (lt_or_eq_of_le hx).elim
      (fun b => Or.inr b) (fun eq => Or.inl eq)
  letI : Countable S := small
  let Y := Shrink.{0} S
  let iso : S ≃o Y := orderIsoShrink.{0} S
  let d : Segment Y X := {
    e := fun x => (iso.symm x).val
    inc := fun _ _ t => iso.symm.strictMono t
    p := iso ⟨p,l.le⟩
    E := iso ⟨E,le_rfl⟩
    lt := iso.strictMono (show (⟨p,l.le⟩ : S) < ⟨E,le_rfl⟩ from l)
    bound := fun z => by rw [OrderIso.symm_apply_apply]; exact (iso.symm z).property
    fill := fun z b => by
      rw [OrderIso.symm_apply_apply] at b
      exact ⟨iso ⟨z,b.le⟩,by rw [OrderIso.symm_apply_apply]⟩ }
  refine ⟨Y,inferInstance,iso.symm.injective.countable,inferInstance,⟨d.bands ?_⟩⟩
  intro i
  simp only [d,OrderIso.symm_apply_apply]
  exact w (toLex (i,high K X))

end Band


section Readout
open OneY.PairPTO.ACA

theorem full (pos : ⊥ < a) (ne : NoEnum a)
    (old : ∀ x, x < a → (Set.Iio x).Countable)
    (K r : ℕ) (ρ : ℕ → ℕ) (η : ℕ → ℕ → Prop) :
    (Sentence.scheme K r).Real standard (fun _ => True) ρ η :=
  (Sentence.reflection_full ρ η K r).mpr (hasBands K (r+1) pos ne old)

variable {Y : Type} [LinearOrder Y] [OrderBot Y] [WellFoundedLT Y] {b : Y}

/-- For set domains smaller than the full powerset we exhibit the exact
two sets that are read. The second uses *only* rows whose endpoints
are in the old segment, including its last point. -/
def oldCode (K r : ℕ) (E : Y) (e : ℕ ≃ Set.Iic E) (v : ℕ) : Prop :=
  let i := v.unpair.1.unpair.1
  let q := Sentence.key e K v.unpair.1.unpair.2
  let x := e v.unpair.2.unpair.1
  let y := e v.unpair.2.unpair.2
  ∃ l : i < r, Fits q x ∧ row ⟨i,l⟩ (mapKey Subtype.val q) x.val y.val


/-- The ambient order may itself be externally countable. We only use
non-exhaustion of this single family of explicitly defined term ranges.
Even their sizes and enumerability are irrelevant here. -/
def Omits (K r : ℕ) (b : Y) : Prop :=
  ∀ γ, γ < b → ∃ z, z < b ∧ z ∉ (selectors (grid K r Y) b).generated γ

theorem local_codes (pos : ⊥ < b) (K r : ℕ) (omitRange : Omits K (r+1) b)
    (old : ∀ x, x < b → (Set.Iio x).Countable) :
    ∃ E, E < b ∧ Nonempty (ℕ ≃ Set.Iic E) ∧
      ∀ e : ℕ ≃ Set.Iic E, ∀ D : (ℕ → Prop) → Prop,
        D (Sentence.orderSet e) → D (oldCode K (r+1) E e) →
        ∀ ρ η, (Sentence.scheme K r).Real standard D ρ η := by
  let S := grid K (r+1) Y
  obtain ⟨p,_,pb,first,_⟩ := reach S (omitRange ⊥ pos)
  obtain ⟨E,l,h,_,stable⟩ := reach S (omitRange p pb)
  have good (i : Fin (r+1)) : row i (high K Y) p E :=
    (stable (toLex (i,high K Y)) p l).mpr (first _)
  let W := (segment l).bands good
  have eq (j : ℕ) (q : Key K (Set.Iic E)) (x y : Set.Iic E) :
      W.R j q x y ↔ ∃ a : j < r+1,
        Fits q x ∧ row ⟨j,a⟩ (mapKey Subtype.val q) x.val y.val := Iff.rfl
  have small : (Set.Iic E).Countable :=
    ((old E h).insert E).mono fun x hx => (lt_or_eq_of_le hx).elim
      (fun w => Or.inr w) (fun z => Or.inl z)
  letI := small.to_subtype
  letI := Sentence.infinite W
  refine ⟨E,h,inferInstance,?_⟩
  intro e D mem order ρ η
  have agree : Sentence.atomSet e W = oldCode K (r+1) E e :=
    funext fun i => propext (eq _ _ _ _)
  rw [← agree] at order
  have wf := (Sentence.read_induction (Sentence.names_order e)).mpr inferInstance
  exact (Sentence.reflection_nat D ρ η K (r+1)).mpr
    ⟨_,mem,_,order,⟨_,_,e,W,Sentence.names_order e,Sentence.names_table e W⟩,
      fun P _ => wf P trivial⟩

theorem codes (pos : ⊥ < b) (ne : NoEnum b)
    (old : ∀ x, x < b → (Set.Iio x).Countable) (K r : ℕ) :
    ∃ E, E < b ∧ Nonempty (ℕ ≃ Set.Iic E) ∧
      ∀ e : ℕ ≃ Set.Iic E, ∀ D : (ℕ → Prop) → Prop,
        D (Sentence.orderSet e) → D (oldCode K (r+1) E e) →
        ∀ ρ η, (Sentence.scheme K r).Real standard D ρ η := by
  apply local_codes pos K r _ old
  intro γ l
  let S := grid K (r+1) Y
  exact ne.omits l ((selectors S b).small (selectors_below S pos) l old)

theorem restricted (pos : ⊥ < b) (ne : NoEnum b)
    (old : ∀ x, x < b → (Set.Iio x).Countable) (K r : ℕ) (D : (ℕ → Prop) → Prop)
    (read : ∀ E, E < b → Nonempty (ℕ ≃ Set.Iic E) →
      ∃ e : ℕ ≃ Set.Iic E, D (Sentence.orderSet e) ∧ D (oldCode K (r+1) E e)) :
    ∀ ρ η, (Sentence.scheme K r).Real standard D ρ η := by
  obtain ⟨E,h,inf,out⟩ := codes pos ne old K r
  obtain ⟨e,s,t⟩ := read E h inf
  exact out e D s t

end Readout

end OmegaY.PTO.Gap.Hull

#print axioms OmegaY.PTO.Gap.Hull.reach
#print axioms OmegaY.PTO.Gap.Hull.hasBands
#print axioms OmegaY.PTO.Gap.Hull.local_codes
#print axioms OmegaY.PTO.Gap.Hull.restricted
