import OneYTruth.BareGap.LocalTuple

/-! All queries in a reflection step have parameters available in each pool. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open EdgeCode
open BoundedDef (up place place_val)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

section
variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)} {b : X → Axis H}

variable (ord : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    {d : X → Num V} {q : X → Key k (Axis H)}

namespace Def
include ord

theorem low (t : TupleVar H Γ n g f) (e : Point H Γ b) :
    Def H Γ (fun x => Low (f x) (b x)) := by
  refine ix ord t.width ?_
  intro Z Θ π m y l
  exact Eval.axis_lt ((t.comp m).atIndex (u := y) l) (m.point e)

theorem mono (t : TupleVar H Γ n g f) :
    Def H Γ (fun x => StrictMono (f x)) := by
  have h : Def H Γ (fun x => ∀ i j, i < j → f x i < f x j) := by
    refine ix ord t.width ?_
    intro Z Θ π m i l
    refine ix ord (m.term t.width) ?_
    intro W Λ ρ a j r
    let w := (t.comp m).comp a
    have v := (mem (V := V) (a.term l) r).congr (Q := fun z => i (ρ z) < j z)
      (fun z => (ord _ _).symm)
    exact v.imp (Eval.axis_lt (w.atIndex (u := fun z => i (ρ z)) (a.term l))
      (w.atIndex (u := j) r))
  exact h.congr fun _ => ⟨fun a _ _ l => a _ _ l,fun a _ _ l => a l⟩

theorem freeze (t : TupleVar H Γ n g f) (e : Point H Γ b)
    {g' : X → Old V} {f' : ∀ x, Tuple (n x) (Axis H)} (t' : TupleVar H Γ n g' f') :
    Def H Γ (fun x => Freeze (b x) (f x) (f' x)) := by
  refine ix ord t.width ?_
  intro Z Θ π m i l
  have w := (t.comp m).atIndex (u := i) l
  exact (Eval.axis_lt w (m.point e)).imp (Eval.axis_eq ((t'.comp m).atIndex (u := i) l) w)

include P D

theorem below (t : TupleVar H Γ n g f) (code : Term H Γ (fun x => (d x).val))
    (j : Fin r) (w : KeyVar H Γ q) :
    Def H Γ (fun x => InternalHull.Below (DiagramCode.decode A (n x) (d x)) (f x)
      (InternalHull.Price j (q x))) := by
  refine finite H ?_
  intro b
  refine forms ord t.width ?_
  intro Z Θ π m s l
  refine ix ord (m.term t.width) ?_
  intro W Λ ρ a y r
  have bit := bit P D (s := fun z => s (ρ z)) (u := y) (v := fun _ => none)
    b (a.term (m.term code)) (fun i => a.term (l i)) r (a.term (m.term t.width))
  exact bit.imp ((((t.comp m).key (s := s) l).comp a).earlier (w.comp (m.trans a)) b j)

omit ord P D [LinearOrder (Num V)] in
theorem existsNum {S : X → Num V → Prop} (H : HeadData V)
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ y : Z → Num V, Term H Θ (fun z => (y z).val) → Def H Θ (fun z => S (π z) (y z))) :
    Def H Γ (fun x => ∃ y, S x y) :=
  (p Prod.fst (Map.fst H Γ nat) Prod.snd (Term.snd H _ _)).ex (numbers H)

omit ord P D [LinearOrder (Num V)] in
theorem fits (w : KeyVar H Γ q) (y : Point H Γ b) :
    Def H Γ (fun x => PTO.Fits (q x) (b x)) := by
  have le (i j : Fin k) : Def H Γ (fun x => q x i ≤ q x j) := by
    apply (Eval.axis_lt (w.part j) (w.part i)).neg.congr
    intro x
    rw [Axis.lt_iff,place_val,place_val,DiagramCode.mark_lt (w.valid _ _),not_lt]
  have mon : Def H Γ (fun x => Monotone (fun i => q x i)) := by
    apply (finite H (fun i => finite H (fun j =>
      (constProp H (i ≤ j)).imp (le i j)))).congr
    exact fun x => ⟨fun f i j => f i j, fun f _ _ l => f l⟩
  refine mon.and (finite H ?_)
  intro i
  apply ((Eval.axis_eq (w.part i) (Eval.constAxis (a H))).or
    (Eval.axis_lt y (w.part i)).neg).congr
  intro x
  have v := w.valid x i
  generalize q x i = u at v ⊢
  cases u with
  | top => simp [place]
  | coe z =>
    have l := (v z rfl).ne
    simp [place,l]

end Def
end

variable {R : X → InternalHull.Rel k r (Axis H)}

open Def

def Oracle (H : HeadData V) (Γ : Set (X → U)) (R : X → InternalHull.Rel k r (Axis H)) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π → ∀ (j : Fin r)
    {q : Y → Key k (Axis H)} {b c : Y → Axis H}, KeyVar H Δ q →
    Point H Δ b → Point H Δ c → (∀ x, b x < a H) →
    Def H Δ (fun x => R (π x) (InternalHull.Price j (q x)) (b x) (c x))

namespace Oracle

theorem comp (d : Oracle H Γ R) {π : Y → X} (m : Map H Δ Γ π) : Oracle H Δ (R ∘ π) :=
  fun _ l => d _ (m.trans l)

variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)} {b : X → Axis H}

variable (ord : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (rep : Oracle H Γ R)
    {d : X → Num V} {q : X → Key k (Axis H)}

include ord P D rep

theorem ends (t : TupleVar H Γ n g f) (code : Term H Γ (fun x => (d x).val))
    (e : Point H Γ b) :
    Def H Γ (fun x => ∀ (j : Fin r) (s : Form k (n x)) u,
      (DiagramCode.decode A (n x) (d x)).ends j s u →
        R x (InternalHull.Price j (value s (f x))) (f x u) (b x)) := by
  refine finite H ?_
  intro j
  refine forms ord t.width ?_
  intro Z Θ π m s l
  refine ix ord (m.term t.width) ?_
  intro W Λ ρ a y r
  have bit := bit P D (s := fun z => s (ρ z)) (u := y) (v := fun _ => none)
    j (a.term (m.term code)) (fun i => a.term (l i)) r (a.term (m.term t.width))
  exact bit.imp (rep _ (m.trans a) j (((t.comp m).key (s := s) l).comp a)
    ((t.comp (m.trans a)).atIndex (u := y) r) ((m.trans a).point e)
    (fun z => TupleCode.below (t.coded _) _))

theorem inner (t : TupleVar H Γ n g f) (code : Term H Γ (fun x => (d x).val)) :
    Def H Γ (fun x => ∀ (j : Fin r) (s : Form k (n x)) u v,
      (DiagramCode.decode A (n x) (d x)).inner j s u v →
        R x (InternalHull.Price j (value s (f x))) (f x u) (f x v)) := by
  refine finite H ?_
  intro j
  refine forms ord t.width ?_
  intro Z Θ π m s l
  refine ix ord (m.term t.width) ?_
  intro W Λ ρ a y r
  refine ix ord (a.term (m.term t.width)) ?_
  intro E Ξ σ c v u
  let z := m.trans (a.trans c)
  have bit := bit P D (s := fun w => s (ρ (σ w))) (u := fun w => y (σ w))
    (v := fun w => some (v w)) j (z.term code) (fun i => c.term (a.term (l i)))
    (c.term r) u
  exact bit.imp (rep _ z j (((t.comp m).key (s := s) l).comp (a.trans c))
    ((t.comp z).atIndex (u := fun w => y (σ w)) (c.term r))
    ((t.comp z).atIndex (u := v) u) (fun w => TupleCode.below (t.coded _) _))

theorem holds (t : TupleVar H Γ n g f) (code : Term H Γ (fun x => (d x).val))
    (e : Point H Γ b) :
    Def H Γ (fun x => Holds (TupleCode.language H (DiagramCode.Coded A)) (R x)
      (DiagramCode.decode A (n x) (d x)) (f x) (b x)) := by
  exact ((Def.mono ord t).and ((Def.low ord t e).and
    ((inner ord P D rep t code).and (ends ord P D rep t code e)))).congr fun x =>
      ⟨fun ⟨a,b,c,d⟩ => ⟨t.coded _,a,b,c,d⟩,fun h => ⟨h.mono,h.low,h.inner,h.ends⟩⟩

theorem answer (t : TupleVar H Γ n g f) (code : Term H Γ (fun x => (d x).val))
    (e : Point H Γ b) :
    Def H Γ (fun x => Answer (TupleCode.language H (DiagramCode.Coded A)) (R x)
      (DiagramCode.decode A (n x) (d x)) (f x) (b x)) := by
  have test : Def H Γ (fun x => ∃ y, Coded H (n x) y ∧
      Holds (TupleCode.language H (DiagramCode.Coded A)) (R x)
        (DiagramCode.decode A (n x) (d x)) y (b x) ∧ Freeze (b x) (f x) y) := by
    refine some_tuple ord t.width ?_
    intro Z Θ π m u y v
    exact (holds ord P D (rep.comp m) v (m.term code) (m.point e)).and
      (Def.freeze ord (t.comp m) (m.point e) v)
  exact test.congr fun x => exists_congr fun y =>
    ⟨fun l => l.2,fun l => ⟨l.1.code,l⟩⟩

theorem failed (t : TupleVar H Γ n g f) (code : Term H Γ (fun x => (d x).val))
    (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l : X → Axis H} (y : Point H Γ l) :
    Def H Γ (fun x => Failed (TupleCode.language H (DiagramCode.Coded A)) (R x)
      (b x) (InternalHull.Price j (q x)) (l x) (DiagramCode.decode A (n x) (d x)) (f x)) := by
  exact ((holds ord P D rep t code e).and ((Def.below ord P D t code j w).and
    (answer ord P D rep t code y).neg)).congr fun _ =>
      (and_iff_right (DiagramCode.stored A _ _)).symm

theorem hasFailure (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l v : X → Axis H} (y : Point H Γ l) (u : Point H Γ v) :
    Def H Γ (fun x => ∃ m : Num V, ∃ E f, Low f (v x) ∧
      Failed (TupleCode.language H (DiagramCode.Coded A)) (R x)
        (b x) (InternalHull.Price j (q x)) (l x) (n := m) E f) := by
  have h : Def H Γ (fun x => ∃ m d : Num V, ∃ f, Coded H m f ∧ Low f (v x) ∧
      Failed (TupleCode.language H (DiagramCode.Coded A)) (R x)
        (b x) (InternalHull.Price j (q x)) (l x) (DiagramCode.decode A m d) f) := by
    refine existsNum H ?_
    intro Z Θ π t m a
    refine existsNum H ?_
    intro W Λ ρ z d c
    refine some_tuple ord (z.term a) ?_
    intro E Φ σ o g f r
    let p := t.trans (z.trans o)
    exact (Def.low ord r (p.point u)).and
      (failed ord P D (rep.comp p) r (o.term c) (p.point e) j (w.comp p) (p.point y))
  apply h.congr
  intro x
  constructor
  · rintro ⟨m,d,f,_,l,h⟩
    exact ⟨m,_,f,l,h⟩
  rintro ⟨m,E,f,l,h⟩
  obtain ⟨d,rfl⟩ := (DiagramCode.enumeration A m E).mp h.1
  exact ⟨m,d,f,h.2.1.code,l,h⟩

theorem request (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l : X → Axis H} (y : Point H Γ l) :
    Def H Γ (fun x => InternalHull.Request (TupleCode.language H (DiagramCode.Coded A)) (R x)
        (InternalHull.Price j (q x)) (l x) (b x)) := by
  apply (hasFailure ord P D rep e j w y e).neg.congr
  intro x
  constructor
  · intro h
    by_contra a
    obtain ⟨m,E,f,k⟩ := InternalHull.failure a
    exact h ⟨m,E,f,k.2.1.low,k⟩
  rintro req ⟨m,E,f,_,ok,holds,sub,bad⟩
  exact bad (req m E ok f holds sub)

theorem clause (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l : X → Axis H} (y : Point H Γ l) :
    Def H Γ (fun x => l x < b x ∧ PTO.Fits (q x) (l x) ∧
      InternalHull.Request (TupleCode.language H (DiagramCode.Coded A)) (R x)
        (InternalHull.Price j (q x)) (l x) (b x)) :=
  (Eval.axis_lt y e).and ((Def.fits w y).and (request ord P D rep e j w y))


end Oracle
#print axioms Oracle.clause
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
