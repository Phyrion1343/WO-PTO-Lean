import OneYTruth.OmegaPTO.Native

/-! Interface between actual expansion ranks and the two diagram arguments.
A label is allowed to depend on the complete diagram. A sentinel certificate
can depend on the entire history and the stage at which a point is selected. -/

namespace OmegaY.PTO
open Expansion Dynamics Ordinal
open scoped Ordinal

variable {X : Type} {R : X → X → Prop}

structure Labeling (R : X → X → Prop) where
  label : GeneratedExpr → X → Prop
  lower : ∀ {s x}, label s x → s.val.val ≠ [] → ∀ i, ∃ y, label (child s i) y ∧ R y x

theorem Labeling.bound [IsWellOrder X R] (d : Labeling R)
    {s : GeneratedExpr} {x : X} (l : d.label s x) : rho s ≤ typein R x := by
  induction x using (IsWellFounded.wf (r:=R)).induction generalizing s with
  | h x ih =>
    by_cases h : s.val.val = []
    · by_contra! p
      obtain ⟨u,e,t⟩ := below p
      rcases (Dynamics.Path.of_desc t).eq_or_first_step with f|⟨_,q,_⟩
      · exact (ne_of_lt p (e.symm.trans (congrArg rho (Subtype.ext f)))).elim
      · exact q.1 h
    refine (first_cofinal s h).2 ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨y,a,r⟩ := d.lower l h i
    exact Order.succ_le_iff.mpr ((ih y r a).trans_lt ((typein_lt_typein R).mpr r))

theorem Labeling.child_bound [IsWellOrder X R] (d : Labeling R)
    {D n : Nat} (l : ∃ x, d.label (child (root D) n) x) :
    rho (child (root D) n) < type R := by
  obtain ⟨x,h⟩ := l
  exact (d.bound h).trans_lt (typein_lt_type _ _)

/-- A fresh finite continuation can be chosen after an earlier point is specified. -/
structure Run (R : X → X → Prop) (E : X) (w : GeneratedExpr) where
  born : X → Nat
  marked : Nat → X → GeneratedExpr → Prop
  start : marked 0 E w
  last : ∀ x, x = E ∨ R x E
  reset : ∀ {m x s}, marked m x s → ∀ y, R y x →
    ∀ l, m ≤ l → born y ≤ l → ∃ t, marked l y t ∧ Desc t.val s.val

namespace Run
variable {E : X} {w : GeneratedExpr} (d : Run R E w)

theorem accessible {m x s} (h : d.marked m x s) : Acc R x := by
  induction s using (IsWellFounded.wf (r:=Before)).induction generalizing m x with
  | h s ih =>
    refine Acc.intro _ fun y l => ?_
    obtain ⟨t,f,p⟩ := d.reset h y l _ (le_max_left _ _) (le_max_right _ _)
    exact ih t ((before_iff _ _).mpr p) f

include d in
theorem wellFounded : WellFounded R := by
  refine ⟨fun x => ?_⟩
  rcases d.last x with e|t
  · exact e.symm ▸ d.accessible d.start
  · exact (d.accessible d.start).inv t

variable [IsWellOrder X R]

theorem rank_le {m x s} (h : d.marked m x s) : typein R x ≤ rho s := by
  induction x using (IsWellFounded.wf (r:=R)).induction generalizing m s with
  | h x ih =>
    apply le_of_forall_lt
    intro a l
    obtain ⟨y,rfl⟩ := typein_surj R (l.trans (typein_lt_type _ x))
    have p := (typein_lt_typein R).mp l
    obtain ⟨t,f,q⟩ := d.reset h y p _ (le_max_left _ _) (le_max_right _ _)
    exact (ih y p f).trans_lt ((rho_lt_iff _ _).mpr q)

include d in
theorem bound : type R ≤ Order.succ (rho w) := by
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := typein_surj R l
  have p : typein R x ≤ typein R E := by
    rcases d.last x with e|t
    · exact (congrArg (typein R) e).le
    · exact ((typein_lt_typein R).mpr t).le
  exact Order.lt_succ_of_le (p.trans (d.rank_le d.start))

-- One fixed first child suffices even for infinitely many semantic stages.
include d in
theorem below_seed {D N : Nat} (p : Desc w.val (child (root D) N).val) :
    type R < b D :=
  (d.bound.trans (Order.succ_le_iff.mpr ((rho_lt_iff w _).mpr p))).trans_lt
    (child_lt _ (seed_nonempty D) N)

end Run
end OmegaY.PTO

#print axioms OmegaY.PTO.Labeling.child_bound
#print axioms OmegaY.PTO.Run.wellFounded
#print axioms OmegaY.PTO.Run.below_seed
