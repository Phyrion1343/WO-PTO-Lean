import OneYTruth.WeakTR.FirstBound
import OneYTruth.WeakTR.Coding

/-! Realize all arithmetic tests by constructible relations, using the head of hereditarily countable objects. Nothing here requires an externally standard number sort. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open Reduct

def Realized (A : Numbers B) (q : N → N → Prop) :=
  ∃ r : Obj A, L r ∧ ∀ i j, Graph.Entry (V A) r (num A i) (num A j) ↔ q i j

theorem test_graph [Nonempty N] [Nonempty R] [Nonempty O]
    {c} (s : Source.Model c B) (A : Numbers B) (t : ℕ) : Realized A (B.test t) := by
  let g := Source.Model.plain B s
  let T := Bare.Shell.classHead (C:=reduct B) g A
  let H := T.head g
  let f := T.inside g
  obtain ⟨r,e⟩ := TestGraphs.relation H.model (BareRun.formula t) (NatPlus.wObj H)
  have k : HC (f.j r) := ((T.copy _).symm r).property
  refine ⟨f.j r,k.inside,fun i j => ?_⟩
  change Graph.Entry (V A) (f.j r) _ _ ↔ (reduct B).test t i j
  erw [← f.num i,← f.num j,← f.agrees g t i j]
  let a := OldInduction.old H (f.e i)
  let b := OldInduction.old H (f.e j)
  obtain ⟨p,h⟩ := Image.pair H.model a b
  have m : Graph.Entry (part (T.rel g)) r a b ↔ Mem (part (T.rel g)) p r := by
    constructor
    · rintro ⟨u,v,w⟩
      exact Image.pair_unique H.model w h ▸ v
    exact fun v => ⟨p,v,h⟩
  erw [SetTree.entry_iff,← f.pair h,f.faithful,← m,e,
    and_iff_right (NatPlus.mem H (f.e i)),and_iff_right (NatPlus.mem H (f.e j))]
  rfl

/- An internal real with no extraneous members. -/
noncomputable def obj (A : Numbers B) (r : R) : Obj A :=
  (SetTree.real A (P:=B.read r) ⟨r,rfl⟩).choose

theorem subset (A : Numbers B) (r : R) : ∀ z, mem z (obj A r) → mem z (omega A) :=
  (SetTree.real A (P:=B.read r) ⟨r,rfl⟩).choose_spec.1

theorem bits (A : Numbers B) (r : R) (i : N) : mem (num A i) (obj A r) ↔ B.mem i r :=
  (SetTree.real A (P:=B.read r) ⟨r,rfl⟩).choose_spec.2 i

theorem full (A : Numbers B) (i : N) : mem (num A i) (omega A) :=
  (numbers _ _).mpr ⟨i,rfl⟩

theorem obj_ext {r u : R} (A : Numbers B) :
    obj A r = obj A u ↔ B.read r = B.read u := by
  constructor
  · intro e
    funext i
    exact propext ((bits A r i).symm.trans (e.symm ▸ bits A u i))
  intro e
  apply SetTree.ext
  intro x
  by_cases h : mem x (omega A)
  · obtain ⟨i,rfl⟩ := (numbers _ _).mp h
    exact (bits _ _ _).trans ((Iff.of_eq (congrFun e i)).trans (bits _ _ _).symm)
  exact iff_of_false (mt (subset _ _ _) h) (mt (subset _ _ _) h)

def InnerSet (A : Numbers B) (p : N → Prop) :=
  ∃ x : Obj A, L x ∧ ∀ i, mem (num A i) x ↔ p i

abbrev Real (A : Numbers B) := {r : R // L (obj A r)}

theorem small_real {r : R} (h : InnerSet A (B.read r)) : L (obj A r) := by
  obtain ⟨x,l,m⟩ := h
  have d : Unary (fun y => mem y x) := fun t => Relative.Def.mem t (.const l)
  obtain ⟨y,k,e⟩ := d.separate (omega_L A)
  have eq : obj A r = y := by
    apply SetTree.ext
    intro z
    rw [e]
    refine ⟨fun p => ⟨subset _ _ _ p,?_⟩,?_⟩
    · obtain ⟨i,rfl⟩ := (numbers _ _).mp (subset _ _ _ p)
      exact (m _).mpr ((bits _ _ _).mp p)
    rintro ⟨w,t⟩
    obtain ⟨i,rfl⟩ := (numbers _ _).mp w
    exact (bits _ _ _).mpr ((m _).mp t)
  exact eq.symm ▸ k

theorem has_name {p : N → Prop} (h : InnerSet A p) : ∃ r : Real A, B.read r.val = p := by
  obtain ⟨r,rfl⟩ := (SetTree.encodes A p).mp ⟨h.choose,h.choose_spec.2⟩
  exact ⟨⟨r,small_real h⟩,rfl⟩

instance (A : Numbers B) : Nonempty (Real A) := by
  have d : InnerSet A (fun _ => True) := ⟨_,omega_L _,fun i => iff_true_intro (full _ i)⟩
  exact ⟨(has_name d).choose⟩

#print axioms test_graph
end Inner

end OneY.WeakTR.Source
