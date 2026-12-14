import OneYTruth.Gap.BoundedQuery

/-!
# The positive and negative parts of a reflection request

For a variable old valuation and a variable numerical diagram, the
satisfaction test is bounded. This includes the existential search
for a replacement valuation, preserving every frozen position.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)} {b : X → Axis H}

variable (ord : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (rep : RowMatrix.Represents H A T R)
    {d : X → Num V} {q : X → Key k (Axis H)}

namespace Def
include ord

theorem low (t : TupleVar H Γ n g f) (e : Point H Γ b) :
    Def V Γ (fun x => Low (f x) (b x)) := by
  refine ix ord t.width H ?_
  intro Z Θ π m y l
  exact Eval.axis_lt ((t.comp m).atIndex (u := y) l) (m.point e)

theorem mono (t : TupleVar H Γ n g f) :
    Def V Γ (fun x => StrictMono (f x)) := by
  have h : Def V Γ (fun x => ∀ i j, i < j → f x i < f x j) := by
    refine ix ord t.width H ?_
    intro Z Θ π m i l
    refine ix ord (m.term t.width) H ?_
    intro W Λ ρ a j r
    let w := (t.comp m).comp a
    have v := (mem (V := V) (a.term l) r).congr (Q := fun z => i (ρ z) < j z)
      (fun z => (ord _ _).symm)
    exact v.imp (Eval.axis_lt (w.atIndex (u := fun z => i (ρ z)) (a.term l))
      (w.atIndex (u := j) r))
  exact h.congr fun _ => ⟨fun a _ _ l => a _ _ l,fun a _ _ l => a l⟩

theorem freeze (t : TupleVar H Γ n g f) (e : Point H Γ b)
    {g' : X → Old V} {f' : ∀ x, Tuple (n x) (Axis H)} (t' : TupleVar H Γ n g' f') :
    Def V Γ (fun x => Freeze (b x) (f x) (f' x)) := by
  refine ix ord t.width H ?_
  intro Z Θ π m i l
  have w := (t.comp m).atIndex (u := i) l
  exact (Eval.axis_lt w (m.point e)).imp (Eval.axis_eq ((t'.comp m).atIndex (u := i) l) w)

include P D

theorem below (t : TupleVar H Γ n g f) (code : Term Γ (fun x => (d x).val))
    (j : Fin r) (w : KeyVar H Γ q) :
    Def V Γ (fun x => InternalHull.Below (DiagramCode.decode A (n x) (d x)) (f x)
      (InternalHull.Price j (q x))) := by
  refine finite H.height ?_
  intro b
  refine forms ord t.width H ?_
  intro Z Θ π m s l
  refine ix ord (m.term t.width) H ?_
  intro W Λ ρ a y r
  have bit := bit P D (s := fun z => s (ρ z)) (u := y) (v := fun _ => none)
    b (a.term (m.term code)) (fun i => a.term (l i)) r (a.term (m.term t.width))
  exact bit.imp ((((t.comp m).key (s := s) l).comp a).earlier (w.comp (m.trans a)) b j)

include rep

theorem ends (t : TupleVar H Γ n g f) (code : Term Γ (fun x => (d x).val))
    (e : Point H Γ b) :
    Def V Γ (fun x => ∀ (j : Fin r) (s : Form k (n x)) u,
      (DiagramCode.decode A (n x) (d x)).ends j s u →
        R (InternalHull.Price j (value s (f x))) (f x u) (b x)) := by
  refine finite H.height ?_
  intro j
  refine forms ord t.width H ?_
  intro Z Θ π m s l
  refine ix ord (m.term t.width) H ?_
  intro W Λ ρ a y r
  have bit := bit P D (s := fun z => s (ρ z)) (u := y) (v := fun _ => none)
    j (a.term (m.term code)) (fun i => a.term (l i)) r (a.term (m.term t.width))
  exact bit.imp (edge rep j (((t.comp m).key (s := s) l).comp a)
    ((t.comp (m.trans a)).atIndex (u := y) r) ((m.trans a).point e)
    (fun z => TupleCode.below (t.coded _) _))

theorem inner (t : TupleVar H Γ n g f) (code : Term Γ (fun x => (d x).val)) :
    Def V Γ (fun x => ∀ (j : Fin r) (s : Form k (n x)) u v,
      (DiagramCode.decode A (n x) (d x)).inner j s u v →
        R (InternalHull.Price j (value s (f x))) (f x u) (f x v)) := by
  refine finite H.height ?_
  intro j
  refine forms ord t.width H ?_
  intro Z Θ π m s l
  refine ix ord (m.term t.width) H ?_
  intro W Λ ρ a y r
  refine ix ord (a.term (m.term t.width)) H ?_
  intro E Ξ σ c v u
  let z := m.trans (a.trans c)
  have bit := bit P D (s := fun w => s (ρ (σ w))) (u := fun w => y (σ w))
    (v := fun w => some (v w)) j (z.term code) (fun i => c.term (a.term (l i)))
    (c.term r) u
  exact bit.imp (edge rep j (((t.comp m).key (s := s) l).comp (a.trans c))
    ((t.comp z).atIndex (u := fun w => y (σ w)) (c.term r))
    ((t.comp z).atIndex (u := v) u) (fun w => TupleCode.below (t.coded _) _))

theorem holds (t : TupleVar H Γ n g f) (code : Term Γ (fun x => (d x).val))
    (e : Point H Γ b) :
    Def V Γ (fun x => Holds (TupleCode.language H (DiagramCode.Coded A)) R
      (DiagramCode.decode A (n x) (d x)) (f x) (b x)) := by
  exact ((mono ord t).and ((low ord t e).and
    ((inner ord P D rep t code).and (ends ord P D rep t code e)))).congr fun x =>
      ⟨fun ⟨a,b,c,d⟩ => ⟨t.coded _,a,b,c,d⟩,fun h => ⟨h.mono,h.low,h.inner,h.ends⟩⟩

theorem answer (t : TupleVar H Γ n g f) (code : Term Γ (fun x => (d x).val))
    (e : Point H Γ b) :
    Def V Γ (fun x => Answer (TupleCode.language H (DiagramCode.Coded A)) R
      (DiagramCode.decode A (n x) (d x)) (f x) (b x)) := by
  have test : Def V Γ (fun x => ∃ y, Coded H (n x) y ∧
      Holds (TupleCode.language H (DiagramCode.Coded A)) R
        (DiagramCode.decode A (n x) (d x)) y (b x) ∧ Freeze (b x) (f x) y) := by
    refine some_tuple ord t.width ?_
    intro Z Θ π m u y v
    exact (holds ord P D rep v (m.term code) (m.point e)).and
      (freeze ord (t.comp m) (m.point e) v)
  exact test.congr fun x => exists_congr fun y =>
    ⟨fun l => l.2,fun l => ⟨l.1.code,l⟩⟩

theorem failed (t : TupleVar H Γ n g f) (code : Term Γ (fun x => (d x).val))
    (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l : X → Axis H} (y : Point H Γ l) :
    Def V Γ (fun x => Failed (TupleCode.language H (DiagramCode.Coded A)) R
      (b x) (InternalHull.Price j (q x)) (l x) (DiagramCode.decode A (n x) (d x)) (f x)) := by
  exact ((holds ord P D rep t code e).and ((below ord P D t code j w).and
    (answer ord P D rep t code y).neg)).congr fun _ =>
      (and_iff_right (DiagramCode.stored A _ _)).symm

end Def

#print axioms Def.holds
#print axioms Def.failed
end OmegaY.PTO.Gap.Thin.BoundedDef
